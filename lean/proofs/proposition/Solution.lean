import Target

abbrev T (a b : ℕ) := hyperoperation 4 a b
def D (a b : ℕ) := T a (b+1) - T a b

variable {a b m p k : ℕ}

theorem step (a b : ℕ) : T a (b+1) = a ^ T a b := by
  unfold T
  rw [hyperoperation_recursion 3, hyperoperation_three]

theorem up (ha : 1 < a) (b : ℕ) : T a b < T a (b+1) := by
  rw [step]
  exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left ha _)

theorem start (a : ℕ) : T a 0 = 1 := hyperoperation_ge_three_eq_one 1 a

theorem grow (ha : 1 < a) (b : ℕ) : b < T a b := by
  induction b with
  | zero => rw [start]; decide
  | succ b ih => exact (Nat.succ_le_of_lt ih).trans_lt (up ha b)

theorem pos (ha : 1 < a) (b : ℕ) : 0 < D a b := Nat.sub_pos_of_lt (up ha b)

theorem factor (ha : 1 < a) (b : ℕ) :
    D a (b+1) = a ^ T a b * (a ^ D a b - 1) := by
  change T a (b+1+1) - T a (b+1) = _
  rw [step a (b+1),show T a (b+1) = T a b + D a b from
    (Nat.add_sub_of_le (up ha b).le).symm,pow_add,Nat.mul_sub,mul_one]
  rw [show T a b + D a b = T a (b+1) from Nat.add_sub_of_le (up ha b).le, step]

/-- Each positive modulus divides all sufficiently late consecutive differences. -/
theorem divides (ha : 1 < a) (b : ℕ) (m : ℕ) (hm : 0 < m) (hmb : m ≤ b) :
    m ∣ D a b := by
  induction b generalizing m with
  | zero => omega
  | succ b ih =>
    rw [factor ha, Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hk
    by_cases h0 : k = 0
    · simp [h0]
    have hl := Nat.le_of_dvd hm hk
    have h1 : 1 < p^k := one_lt_pow₀ hp.one_lt h0
    by_cases hpa : p ∣ a
    · apply dvd_mul_of_dvd_left
      have hk' : k < p^k := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)
      exact (pow_dvd_pow_of_dvd hpa k).trans (pow_dvd_pow a (by have := grow ha b; omega))
    · apply dvd_mul_of_dvd_right
      have hc : a.Coprime (p^k) := (hp.coprime_iff_not_dvd.mpr hpa).symm.pow_right k
      have hd := ih _ (Nat.totient_pos.mpr (by omega : 0 < p^k))
        (show (p^k).totient ≤ b by have := Nat.totient_lt _ h1; omega)
      apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega : 0 < a))).mp
      obtain ⟨u,hu⟩ := hd
      rw [hu, pow_mul]
      simpa using ((Nat.ModEq.pow_totient hc).pow u).symm

def towerPrimeSlope (p a : ℕ) := if p = 2 then padicValNat p (a^2-1) - 1
  else padicValNat p (a^(p-1)-1)

theorem lte (ha : 1 < a) (hp : p.Prime) (hpa : ¬p ∣ a) (hb : p ≤ b) :
    padicValNat p (D a (b+1)) = padicValNat p (D a b) + towerPrimeSlope p a := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpos := pos ha b
  have hu : 0 < a ^ D a b - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ ha hpos.ne')
  rw [factor ha, padicValNat.mul (by positivity) hu.ne',
      padicValNat.eq_zero_of_not_dvd (fun h => hpa (hp.dvd_of_dvd_pow h)), zero_add]
  by_cases h2 : p = 2
  · subst p
    have he := even_iff_two_dvd.mpr (divides ha b 2 (by decide) hb)
    have h := padicValNat.pow_two_sub_one ha hpa hpos.ne' he
    have h' := padicValNat.pow_two_sub_one ha hpa (by decide : (2:ℕ) ≠ 0) (by decide)
    have h'' := padicValNat.pow_two_sub_one_ge ha hpa (by decide : (2:ℕ) ≠ 0) (by decide)
    have hv : padicValNat 2 2 = 1 := padicValNat.self (by decide)
    simp only [towerPrimeSlope,ite_true]
    omega
  · have h1 := hp.one_lt
    have hlt : 1 < a^(p-1) := one_lt_pow₀ ha (by omega)
    have hd := divides ha b (p-1) (by omega) (by omega)
    obtain ⟨u,hu'⟩ := hd
    have hpu : ¬ p ∣ p-1 := fun h => by have := Nat.le_of_dvd (show 0 < p-1 by omega) h; omega
    have hu0 : u ≠ 0 := by intro h; rw [hu',h,mul_zero] at hpos; omega
    have hpow := Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr hpa).symm
    have hval := padicValNat.pow_sub_pow (hp.odd_of_ne_two h2) hlt
      ((Nat.modEq_iff_dvd' hlt.le).mp hpow.symm)
      (fun h => hpa (hp.dvd_of_dvd_pow h)) hu0
    rw [one_pow] at hval
    rw [hu', pow_mul, hval, padicValNat.mul (by omega) hu0,
        padicValNat.eq_zero_of_not_dvd hpu, zero_add, add_comm, towerPrimeSlope]
    simp [h2]

variable {r x : ℕ}

theorem growth2 (ha : 1 < a) (x : ℕ) : 2*x ≤ T a x := by
  induction x with
  | zero => simp
  | succ x ih =>
    have h := grow ha x
    rw [step]
    apply le_trans _ (Nat.pow_le_pow_left ha _)
    have h2 : ∀ n : ℕ, 2*n ≤ 2^n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        have := Nat.lt_two_pow_self (n := n)
        omega
    exact le_trans (Nat.mul_le_mul_left 2 h) (h2 _)

theorem growth_sq (ha : 1 < a) (x : ℕ) : x*x ≤ T a (x+1) := by
  rw [step]
  calc
    _ ≤ 2^x * 2^x := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    _ = 2^(2*x) := by rw [two_mul,pow_add]
    _ ≤ 2^T a x := Nat.pow_le_pow_right (by decide) (growth2 ha x)
    _ ≤ _ := Nat.pow_le_pow_left ha _

/-- Prime factors shared by the base and radix eventually exceed every linear bound. -/
theorem rapid (ha : 1 < a) (hr : 1 < r) (hp : p.Prime) (hpa : p ∣ a) (x : ℕ) :
    x*x ≤ padicValNat p (D a (r+x)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← padicValNat_dvd_iff_le (pos ha _).ne',
    show r+x = (r-1+x)+1 by omega, factor ha]
  apply dvd_mul_of_dvd_left
  refine (pow_dvd_pow_of_dvd hpa _).trans (pow_dvd_pow a ?_)
  exact (growth_sq ha x).trans ((strictMono_nat_of_lt_succ (up ha)).monotone (by omega))

theorem linear (ha : 1 < a) (hp : p.Prime) (hpa : ¬ p ∣ a) (hr : p ≤ r) (x : ℕ) :
    padicValNat p (D a (r+x)) = padicValNat p (D a r) + x * towerPrimeSlope p a := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [← Nat.add_assoc, lte ha hp hpa (by omega), ih, Nat.succ_mul, Nat.add_assoc]

theorem all_primes (hr : 1 < r) (hs : Squarefree r) (hm : m ≠ 0) (n : ℕ) :
    r^n ∣ m ↔ ∀ p ∈ r.primeFactors, n ≤ padicValNat p m := by
  constructor
  · intro h p hp
    let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    exact (padicValNat_dvd_iff_le hm).mp ((pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hp) n).trans h)
  · intro h
    have hr0 : r ≠ 0 := by omega
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hr0) hm, Nat.factorization_pow]
    intro p
    simp only [Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ r.primeFactors
    · have h1 := (Nat.squarefree_iff_factorization_le_one hr0).mp hs p
      rw [Nat.factorization_def m (Nat.prime_of_mem_primeFactors hp)]
      exact (Nat.mul_le_mul_left n h1).trans (by simpa using h p hp)
    · have hx : r.factorization p = 0 := by
        by_contra hz
        apply hp
        rw [← Nat.support_factorization]
        exact Finsupp.mem_support_iff.mpr hz
      simp [hx]

def active (r a : ℕ) := r.primeFactors.filter (fun p => ¬p ∣ a)

theorem exists_active (hr : 1 < r) (hs : Squarefree r) (ha : 1 < a) (hra : ¬ r ∣ a) :
    (active r a).Nonempty := by
  by_contra h
  apply hra
  rw [← pow_one r, all_primes hr hs (by omega : a ≠ 0)]
  intro p hp
  let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  rw [← padicValNat_dvd_iff_le (by omega : a ≠ 0), pow_one]
  exact by_contradiction (fun hn => h ⟨p,Finset.mem_filter.mpr ⟨hp,hn⟩⟩)

def best (r a p : ℕ) := p ∈ active r a ∧ ∀ q ∈ active r a, towerPrimeSlope p a ≤ towerPrimeSlope q a

theorem exists_best (hr : 1 < r) (hs : Squarefree r) (ha : 1 < a) (hra : ¬ r ∣ a) :
    ∃ p, best r a p := Finset.exists_min_image _ (fun p => towerPrimeSlope p a) (exists_active hr hs ha hra)

/-- Among the primes of least slope, take the one with least initial valuation. -/
theorem stable (hr : 1 < r) (hs : Squarefree r) (ha : 1 < a) (hp : best r a p) :
    ∃ C : ℕ, ∀ x : ℕ, C + towerPrimeSlope p a + 1 ≤ x →
      ∀ n : ℕ, r^n ∣ D a (r+x) ↔ n ≤ C + x * towerPrimeSlope p a := by
  let S := (active r a).filter (fun q => towerPrimeSlope q a = towerPrimeSlope p a)
  have hS : S.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp.1,rfl⟩⟩
  obtain ⟨q,hq,hmin⟩ := Finset.exists_min_image S (fun q => padicValNat q (D a r)) hS
  obtain ⟨hq',heq⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqr,hqa⟩ := Finset.mem_filter.mp hq'
  let C := padicValNat q (D a r)
  refine ⟨C,?_⟩
  intro x hx n
  rw [all_primes hr hs (pos ha _).ne']
  constructor
  · intro h
    have hlin := linear ha (Nat.prime_of_mem_primeFactors hqr) hqa
      (Nat.le_of_dvd (by omega : 0 < r) (Nat.dvd_of_mem_primeFactors hqr)) x
    rw [heq] at hlin
    exact (h q hqr).trans_eq hlin
  · intro hn l hl
    apply hn.trans
    have hprime := Nat.prime_of_mem_primeFactors hl
    by_cases hd : l ∣ a
    · apply le_trans _ (rapid ha hr hprime hd x)
      have hbound := Nat.mul_le_mul_left x (by omega : towerPrimeSlope p a + 1 ≤ x)
      rw [Nat.mul_add,mul_one] at hbound
      omega
    · have hl' : l ∈ active r a := Finset.mem_filter.mpr ⟨hl,hd⟩
      rw [linear ha hprime hd (Nat.le_of_dvd (by omega : 0 < r) (Nat.dvd_of_mem_primeFactors hl))]
      rcases (hp.2 l hl').eq_or_lt with he|hle
      · rw [he]
        exact Nat.add_le_add_right (hmin l (Finset.mem_filter.mpr ⟨hl',he.symm⟩)) _
      · have hm := Nat.mul_le_mul_left x hle
        rw [Nat.mul_succ] at hm
        omega

theorem ten_sf : Squarefree 10 := by
  exact (Nat.squarefree_mul (by decide : Nat.Coprime 2 5)).mpr
    ⟨Nat.prime_two.squarefree,(by decide : Nat.Prime 5).squarefree⟩

theorem speed_iff (ha : 1 < a) (hp : best 10 a p) (v : ℕ) :
    DecimalConstantSpeed a v ↔ v = towerPrimeSlope p a := by
  obtain ⟨C,hC⟩ := stable (by decide : 1 < 10) ten_sf ha hp
  let L := C + towerPrimeSlope p a + 1
  have h : ∀ x, L ≤ x → ∀ n, Nat.ModEq (10^n) (T a (10+x)) (T a (10+x+1)) ↔
      n ≤ C + x * towerPrimeSlope p a := by
    intro x hx n
    rw [Nat.modEq_iff_dvd' (up ha _).le]
    exact hC x hx n
  constructor
  · rintro ⟨B,_,hB⟩
    let x := L+B
    obtain ⟨_,n,h1,h2,h3,h4⟩ := hB (10+x+1) (by unfold x; omega)
    rw [Nat.add_sub_cancel] at h1 h2
    have hx := h x (by unfold x; omega)
    have hy := h (x+1) (by unfold x; omega)
    rw [hx] at h1 h2
    rw [← Nat.add_assoc, Nat.succ_mul] at hy
    rw [hy] at h3 h4
    omega
  · rintro rfl
    refine ⟨10+L+1,by omega,?_⟩
    intro b hb
    obtain ⟨x,hx,hb'⟩ : ∃ x, L ≤ x ∧ b = 10+x+1 := ⟨b-10-1,by omega,by omega⟩
    subst b
    refine ⟨by omega,C + x*towerPrimeSlope p a,?_⟩
    have hy := h (x+1) (by omega)
    rw [← Nat.add_assoc, Nat.succ_mul] at hy
    rw [Nat.add_sub_cancel, h x hx, h x hx, hy, hy]
    omega


theorem two_slope (ha : 1 < a) (ho : ¬2 ∣ a) (k : ℕ) :
    k ≤ towerPrimeSlope 2 a ↔ Nat.ModEq (2^k) a 1 ∨ 2^k ∣ a+1 := by
  have ha1 : a-1 ≠ 0 := by omega
  have ha2 : a+1 ≠ 0 := by omega
  have h1 : 1 ≤ padicValNat 2 (a-1) := by
    rw [← padicValNat_dvd_iff_le ha1, pow_one]
    omega
  have h2 : 1 ≤ padicValNat 2 (a+1) := by
    rw [← padicValNat_dvd_iff_le ha2, pow_one]
    omega
  have h3 : ¬ 2 ≤ padicValNat 2 (a-1) ∨ ¬ 2 ≤ padicValNat 2 (a+1) := by
    rw [← padicValNat_dvd_iff_le ha1,← padicValNat_dvd_iff_le ha2]
    norm_num
    omega
  simp only [towerPrimeSlope,ite_true]
  rw [show a^2-1 = (a+1)*(a-1) by simpa using Nat.pow_two_sub_pow_two a 1]
  rw [padicValNat.mul ha2 ha1, Nat.ModEq.comm, Nat.modEq_iff_dvd' ha.le,
      padicValNat_dvd_iff_le ha1, padicValNat_dvd_iff_le ha2]
  omega

theorem five_slope (ha : 1 < a) (k : ℕ) :
    k ≤ towerPrimeSlope 5 a ↔ Nat.ModEq (5^k) (a^4) 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h1 := one_lt_pow₀ ha (by decide : (4:ℕ) ≠ 0)
  rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' h1.le,padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt h1)]
  rfl

theorem members (p : ℕ) : p ∈ Nat.primeFactors 10 ↔ p = 2 ∨ p = 5 := by
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp,hd,_⟩
    exact ((hp.dvd_mul (m := 2) (n := 5)).mp hd).imp
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
  · rintro (rfl|rfl) <;> decide

theorem threshold {v : ℕ} (ha : 1 < a) (h10 : ¬10 ∣ a)
    (hv : DecimalConstantSpeed a v) (k : ℕ) :
    DecimalThreshold k a ↔ k ≤ v := by
  obtain ⟨p,hp⟩ := exists_best (by decide) ten_sf ha h10
  rw [(speed_iff ha hp v).mp hv]
  constructor
  · rintro ⟨h2,h5⟩
    obtain ⟨hr,hpa⟩ := Finset.mem_filter.mp hp.1
    rcases (members p).mp hr with rfl|rfl
    · exact (two_slope ha hpa k).mpr (h2.resolve_left hpa)
    · exact (five_slope ha k).mpr (h5.resolve_left hpa)
  · intro h
    constructor
    · by_cases h2 : 2 ∣ a
      · exact Or.inl h2
      exact Or.inr ((two_slope ha h2 k).mp (h.trans
        (hp.2 2 (Finset.mem_filter.mpr ⟨(members _).mpr (.inl rfl), h2⟩))))
    · by_cases h5 : 5 ∣ a
      · exact Or.inl h5
      exact Or.inr ((five_slope ha k).mp (h.trans
        (hp.2 5 (Finset.mem_filter.mpr ⟨(members _).mpr (.inr rfl), h5⟩))))

theorem decimal_exists (ha : 1 < a) (h10 : ¬10 ∣ a) :
    ∃! v, DecimalConstantSpeed a v := by
  obtain ⟨p,hp⟩ := exists_best (by decide) ten_sf ha h10
  exact ⟨_,(speed_iff ha hp _).mpr rfl,fun v => (speed_iff ha hp v).mp⟩

theorem first_level (a : ℕ) : DecimalThreshold 1 a := by
  rw [DecimalThreshold,pow_one,pow_one]
  constructor
  · by_cases h : 2 ∣ a
    · exact Or.inl h
    · exact Or.inr (.inr (by omega))
  · by_cases h : 5 ∣ a
    · exact Or.inl h
    have hp : Nat.Prime 5 := by decide
    exact Or.inr (Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr h).symm)

theorem level_product {q m k : ℕ} (hq : DecimalThreshold k q) (hm : DecimalThreshold k m) :
    DecimalThreshold k (q*m) := by
  constructor
  · rcases hq.1 with h|h|h
    · exact .inl (dvd_mul_of_dvd_left h _)
    · rcases hm.1 with e|e|e
      · exact .inl (dvd_mul_of_dvd_right e _)
      · exact .inr (.inl (by simpa using h.mul e))
      · exact .inr (.inr ((((h.mul_right m).add_right 1).dvd_iff (dvd_refl _)).mpr
          (by simpa using e)))
    · rcases hm.1 with e|e|e
      · exact .inl (dvd_mul_of_dvd_right e _)
      · exact .inr (.inr ((((e.mul_left q).add_right 1).dvd_iff (dvd_refl _)).mpr
          (by simpa using h)))
      · have hx := (Nat.modEq_zero_iff_dvd.mpr h).mul_right m
        rw [add_mul,one_mul,zero_mul] at hx
        exact .inr (.inl (Nat.ModEq.add_right_cancel (Nat.ModEq.refl m)
          (hx.trans (by rw [add_comm]; exact (Nat.modEq_zero_iff_dvd.mpr e).symm))))
  · rcases hq.2 with h|h
    · exact .inl (dvd_mul_of_dvd_left h _)
    rcases hm.2 with e|e
    · exact .inl (dvd_mul_of_dvd_right e _)
    exact .inr (by rw [mul_pow]; simpa using h.mul e)

theorem level_congr {i j l k : ℕ} (h : Nat.ModEq (DecimalEqualityModulus k) i j)
    (hl : l ≤ k+1) : DecimalThreshold l i ↔ DecimalThreshold l j := by
  have h2 : 2 ∣ DecimalEqualityModulus k :=
    dvd_pow_self 2 (Nat.succ_ne_zero k) |>.trans (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) _)
  have h5 : 5 ∣ DecimalEqualityModulus k :=
    dvd_pow_self 5 (Nat.succ_ne_zero k) |>.trans (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _)
  have c2 := h.of_dvd ((pow_dvd_pow 2 hl).trans (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) _))
  have c5 := (h.of_dvd ((pow_dvd_pow 5 hl).trans (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _))).pow 4
  unfold DecimalThreshold
  exact and_congr (or_congr (h.dvd_iff h2)
    (or_congr ⟨c2.symm.trans, c2.trans⟩ ((c2.add_right 1).dvd_iff (dvd_refl _))))
    (or_congr (h.dvd_iff h5) ⟨c5.symm.trans,c5.trans⟩)

theorem wishpool_solution : wishpool_target_prop := by
  intro q m hq hm h10
  have hq10 : ¬10 ∣ q := fun h => h10 (dvd_mul_of_dvd_left h m)
  have hm10 : ¬10 ∣ m := fun h => h10 (dvd_mul_of_dvd_right h q)
  have hqm : 1 < q*m := by nlinarith
  constructor
  · intro x hx
    rcases hx with rfl|rfl|rfl
    · exact decimal_exists hq hq10
    · exact decimal_exists hm hm10
    · exact decimal_exists hqm h10
  intro k
  have hN : 0 < DecimalEqualityModulus k := by unfold DecimalEqualityModulus; positivity
  have cq := Nat.mod_modEq q (DecimalEqualityModulus k)
  have cm := Nat.mod_modEq m (DecimalEqualityModulus k)
  rw [DecimalEqualityResidues, level_congr cq (Nat.le_succ k),
    level_congr cm (Nat.le_succ k), level_congr (cq.mul cm) (le_refl _)]
  constructor
  · rintro ⟨v,w,hv,hw,hk,hmin⟩
    refine ⟨(threshold hqm h10 hk 1).mp (first_level _),Nat.mod_lt _ hN,Nat.mod_lt _ hN,
      (threshold hq hq10 hv k).mpr ?_,(threshold hm hm10 hw k).mpr ?_,?_⟩
    · omega
    · omega
    · rw [threshold hqm h10 hk]
      omega
  · rintro ⟨_,_,_,h1,h2,h3⟩
    obtain ⟨v,hv,_⟩ := decimal_exists hq hq10
    obtain ⟨w,hw,_⟩ := decimal_exists hm hm10
    obtain ⟨u,hu,_⟩ := decimal_exists hqm h10
    have h4 := (threshold hqm h10 hu k).mp (level_product h1 h2)
    have h5 : ¬ (k+1 ≤ v ∧ k+1 ≤ w) := fun h => h3 (level_product
      ((threshold hq hq10 hv _).mpr h.1) ((threshold hm hm10 hw _).mpr h.2))
    rw [threshold hq hq10 hv] at h1
    rw [threshold hm hm10 hw] at h2
    rw [threshold hqm h10 hu] at h3
    have he : u = k := by omega
    exact ⟨v,w,hv,hw,he ▸ hu,by omega⟩

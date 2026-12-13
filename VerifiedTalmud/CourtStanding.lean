import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 25a:5,15–25b:5 and Jerusalem 2:8.
DISPUTE: the Jerusalem comparison is collective. The Bavli also
states individual correspondences. Formalize what each presentation
can identify, separately from the conclusion about judicial standing.
-/
namespace Talmud.CourtStanding
open Catalog

def first (p : Person) := p = moses ∨ p = aaron ∨ p = «samuel-(prophet)»
def later (p : Person) := p = gideon ∨ p = samson ∨ p = yiftach

def comparison (p q : Person) :=
  (p = gideon ∧ q = moses) ∨ (p = samson ∧ q = aaron) ∨
  (p = yiftach ∧ q = «samuel-(prophet)»)

theorem some_parallel (p : Person) : (∃ q, comparison p q) ↔ later p := by
  simp [comparison, later, exists_or]

theorem same_model (p q r : Person) (hq : comparison p q) (hr : comparison p r) :
    q = r := by
  have a : gideon ≠ samson := by decide
  have b : gideon ≠ yiftach := by decide
  have c : samson ≠ yiftach := by decide
  unfold comparison at *
  grind

def respects (status : Person → Nat) :=
  ∀ p q, comparison p q → status p = status q

theorem transfers (s : Person → Nat) (h : respects s) (n : Nat) :
    (s gideon = n ∧ s samson = n ∧ s yiftach = n) ↔
    (s moses = n ∧ s aaron = n ∧ s «samuel-(prophet)» = n) := by
  rw [h gideon moses (.inl ⟨rfl,rfl⟩), h samson aaron (.inr (.inl ⟨rfl,rfl⟩)),
      h yiftach «samuel-(prophet)» (.inr (.inr ⟨rfl,rfl⟩))]

theorem pairwise_is_weaker :
    ∃ s, respects s ∧ s gideon = s moses ∧ s samson = s aaron ∧
      s yiftach = s «samuel-(prophet)» ∧ s gideon ≠ s samson := by
  refine ⟨fun p => if p = gideon ∨ p = moses then 1 else 0, ?_, by decide⟩
  intro p q h
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

/-- A list of names on each side is weaker evidence than an explicit
    pairing. Permuting the names within a uniform class has no effect
    on the standing assigned to either group. -/
theorem order_irrelevant (s : Person → Nat) (h : respects s)
    (a : s moses = s aaron) (b : s aaron = s «samuel-(prophet)») :
    ∀ p q, later p → first q → s p = s q := by
  obtain ⟨hx,hy,hz⟩ := (transfers s h (s aaron)).mpr ⟨a,rfl,b.symm⟩
  intro p q l f
  unfold later at l
  unfold first at f
  grind

theorem collective_not_positional (s : Person → Nat)
    (h : ∀ p q, later p → first q → s p = s q) :
    s yiftach = s aaron ∧ s yiftach = s «samuel-(prophet)» ∧
    s samson = s «samuel-(prophet)» ∧ ¬comparison yiftach aaron := by
  exact ⟨h _ _ (.inr (.inr rfl)) (.inr (.inl rfl)),
         h _ _ (.inr (.inr rfl)) (.inr (.inr rfl)),
         h _ _ (.inr (.inl rfl)) (.inr (.inr rfl)), by unfold comparison; decide⟩

/- MODELING: the names in Exodus 24:9 are observations. Even a
hypothetical grading of the named four would leave the standing of
an unnamed elder undetermined without a separate rule. -/
def explicitName (p : Person) := p = moses ∨ p = aaron ∨ p = nadav ∨ p = abihu

theorem unnamed (p : Person) (h : ¬explicitName p) (score : Person → Nat) (n : Nat) :
    ∃ alternative : Person → Nat, alternative moses = score moses ∧
      alternative aaron = score aaron ∧ alternative nadav = score nadav ∧
      alternative abihu = score abihu ∧ alternative p = n := by
  unfold explicitName at h
  refine ⟨fun q => if p = q then n else score q, ?_⟩
  simp
  grind

def principle (p : Person) (constituted : Person → Prop) (standing : Person → Nat) :=
  p = «rabbi-dosa-b-harkinas» ∧ ∀ q, constituted q → standing q = standing moses

theorem equal_courts (c : Person → Prop) (s : Person → Nat)
    (h : principle «rabbi-dosa-b-harkinas» c s) (g : c «rabban-gamliel») :
    s «rabban-gamliel» = s moses ∧ ∀ p, c p → s p = s «rabban-gamliel» := by
  exact ⟨h.2 _ g, fun p hp => (h.2 p hp).trans (h.2 _ g).symm⟩

/-- Teacher and student are relative to different relations. -/
def greeting (president visitor : Person) (teaches follows : Person → Person → Prop) :=
  teaches visitor president ∧ follows visitor president

theorem distinct_roles (teaches follows : Person → Person → Prop)
    (g : greeting «rabban-gamliel» «rabbi-yehoshua-b-hananyah» teaches follows)
    (rank : Person → Nat) :
    ¬ ((∀ a b, teaches a b → rank a > rank b) ∧
       (∀ a b, follows a b → rank a < rank b)) := by
  rintro ⟨t,f⟩
  exact Nat.lt_asymm (t _ _ g.1) (f _ _ g.2)

theorem separate_scales :
    ∃ teaching office : Person → Nat,
      greeting «rabban-gamliel» «rabbi-yehoshua-b-hananyah»
        (fun a b => teaching a > teaching b) (fun a b => office a < office b) := by
  exact ⟨fun p => if p = «rabbi-yehoshua-b-hananyah» then 1 else 0,
         fun p => if p = «rabban-gamliel» then 1 else 0, by unfold greeting; decide⟩

end Talmud.CourtStanding

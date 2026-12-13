import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 34b:8, 35a:3–4, 35b:2–5.
MODEL: Integer zuz, one maneh equal to a hundred zuz. Compare the two
quoted schedules with the separate argument about redistributing thirty
maneh. Personal gifts are measured separately from the public budget.
-/

namespace Talmud.LinenFunds
open Catalog

def quoted (sage : Person) (am pm : Nat) : Prop :=
  sage = «rabbi-meir» ∧ am = 12 * 100 ∧ pm = 800

def superior (interpreter : Person) (am pm : Nat) : Prop :=
  interpreter = «rav-huna-b-ilai» ∧ am > pm

theorem sameRatio (a b : Nat) (h : quoted «rabbi-meir» a b) :
    3*a = 2*1800 ∧ 3*b = 2*1200 ∧ (a+b) + 1000 = 3000 := by
  unfold quoted at h
  omega

theorem commonPriority (a b : Nat) (h : quoted «rabbi-meir» a b) :
    superior «rav-huna-b-ilai» a b ∧ superior «rav-huna-b-ilai» 1800 1200 := by
  unfold quoted at h
  exact ⟨⟨rfl, by omega⟩, ⟨rfl, by decide⟩⟩

theorem fixedTotal (a b : Nat) (h : a + b = 3000) :
    superior «rav-huna-b-ilai» a b ↔ 1501 ≤ a ∧ b ≤ 1499 := by
  simp only [superior, true_and]
  omega

theorem transferBound (give : Nat) :
    superior «rav-huna-b-ilai» (1800 - give) (1200 + give) ↔ give < 300 := by
  simp only [superior, true_and]
  omega

theorem supplement (a b added : Nat) (h : a+b = 3000+added) :
    superior «rav-huna-b-ilai» a b ↔ 2*b < 3000 + added := by
  simp only [superior, true_and]
  omega

/-- The alternative transmitters report the same requirement. -/
abbrev transferable (reporter : Person) (transferred : Bool) : Prop :=
  (reporter = «rav-huna-bar-yehuda» ∨ reporter = «rav-shmuel-b-yehudah») ∧
  transferred = true

abbrev gift (priest : Person) (value : Nat) (used : Bool) : Prop :=
  (priest = «yishmael-ben-pavi» ∧ value = 100 * 100 ∧ used = true) ∨
  (priest = «rabbi-elazar-b-charsum» ∧ value = 20000 ∧ used = false)

theorem privateOrigin (reporter : Person)
    (h : reporter = «rav-huna-bar-yehuda» ∨ reporter = «rav-shmuel-b-yehudah»)
    (value : Nat) (huse : gift «yishmael-ben-pavi» value true) :
    value > 3000 ∧ transferable reporter true ∧ ¬ transferable reporter false := by
  refine ⟨?_, ⟨h, rfl⟩, fun t => Bool.false_ne_true t.2⟩
  rcases huse with huse | huse <;> omega

theorem priceCounterexample (rule : Nat → Prop)
    (monotone : ∀ a b, a ≤ b → rule a → rule b) :
    ¬ ((∀ v used, gift «yishmael-ben-pavi» v used → (rule v ↔ used = true)) ∧
      (∀ v used, gift «rabbi-elazar-b-charsum» v used → (rule v ↔ used = true))) := by
  rintro ⟨fitsLow, fitsHigh⟩
  have low := (fitsLow 10000 true (Or.inl ⟨rfl,rfl,rfl⟩)).mpr rfl
  have high := (fitsHigh 20000 false (Or.inr ⟨rfl,rfl,rfl⟩)).mp
  exact Bool.false_ne_true (high (monotone 10000 20000 (by decide) low))

theorem dearerRefused (v w : Nat) (a b : Bool)
    (h : gift «yishmael-ben-pavi» v a) (k : gift «rabbi-elazar-b-charsum» w b) :
    w = 2*v ∧ a = true ∧ b = false := by
  simp [gift, «yishmael-ben-pavi», «rabbi-elazar-b-charsum»] at h k
  simp [h, k]

end Talmud.LinenFunds

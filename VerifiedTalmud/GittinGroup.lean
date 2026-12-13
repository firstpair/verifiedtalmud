import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 18a:16–19a:3 and 66b:4. Ten were explicitly told
"all of you". Assume two timely, eligible witnesses and no other defects.
The extra signatures can be missing, delayed as in 18b:4 or ineligible.
DISPUTE: The first two views differ on the extra signatures' role. The
Gemara assigns Rabbi Yehoshua ben Levi one side on role and the other
on the scope of Rabbi Shimon's dispensation.
MODELING: A screen tests only those defects. The exceptional route is
available only for the stated delay and in exigency. No conclusion
about other lengths of delay, routine reliance or actual validity.
An ineligible signature at the beginning is treated separately.
-/

namespace Talmud.GittinGroup
open Catalog

structure Group where
  complete : Prop
  eligible : Prop
  prompt : Prop

/-- Only the two contrasting ordinary tests in 18b:4–5. -/
def ordinary (p : Person) (g : Group) : Prop :=
  g.complete ∧ (p = «rabbi-yochanan-b-napacha» ∨
    (p = «rabbi-shimon-b-lakish» ∧ g.eligible ∧ g.prompt))

theorem stricter_implies (g : Group) (h : ordinary «rabbi-shimon-b-lakish» g) :
    ordinary «rabbi-yochanan-b-napacha» g := by
  exact ⟨h.1, Or.inl rfl⟩

theorem disagreement (g : Group) :
    (ordinary «rabbi-yochanan-b-napacha» g ∧ ¬ ordinary «rabbi-shimon-b-lakish» g) ↔
    g.complete ∧ (¬ g.prompt ∨ ¬ g.eligible) := by
  simp [ordinary, «rabbi-yochanan-b-napacha», «rabbi-shimon-b-lakish»]
  grind

theorem qualification_insufficient :
    ordinary «rabbi-yochanan-b-napacha» ⟨True, True, False⟩ ∧
    ¬ ordinary «rabbi-shimon-b-lakish» ⟨True, True, False⟩ := by
  rw [disagreement]
  simp

theorem promptness_insufficient :
    ordinary «rabbi-yochanan-b-napacha» ⟨True, False, True⟩ ∧
    ¬ ordinary «rabbi-shimon-b-lakish» ⟨True, False, True⟩ := by
  rw [disagreement]
  simp

/-- Two anonymous variants, with the first two eligible witnesses
still timely even if a disqualified signatory preceded them. -/
def variant (p : Person) (guard early : Prop) (g : Group) :=
  p = «rabbi-yochanan-b-napacha» ∧ ordinary p g ∧ (guard → ¬ early)

theorem order_matters (g : Group) (early : Prop) :
    (variant «rabbi-yochanan-b-napacha» False early g ∧
      ¬ variant «rabbi-yochanan-b-napacha» True early g) ↔
    g.complete ∧ early := by
  simp [variant, ordinary]
  grind

/-- For the documented long delay, which combination of roles and
interpretation of Rabbi Shimon makes reliance necessary and sufficient? -/
def screen (allWitnesses broad urgent : Prop) (g : Group) :=
  g.complete ∧ (allWitnesses → g.eligible ∧ (g.prompt ∨ (urgent ∧ broad)))

def mixed (judge teacher : Person) (urgent : Prop) (g : Group) :=
  judge = «rabbi-yehoshua-b-levi» ∧ teacher = «shimon-bar-yochai» ∧
  screen True True urgent g

theorem identify_policy (allWitnesses broad : Prop) :
    (screen allWitnesses broad True ⟨True, True, False⟩ ∧
      ¬ screen allWitnesses broad False ⟨True, True, False⟩) ↔
    allWitnesses ∧ broad := by
  simp [screen]
  grind

theorem benefit_exact (g : Group) :
    (mixed «rabbi-yehoshua-b-levi» «shimon-bar-yochai» True g ∧
     ¬ ordinary «rabbi-shimon-b-lakish» g) ↔
    g.complete ∧ g.eligible ∧ ¬ g.prompt := by
  simp [mixed, screen, ordinary, «rabbi-yochanan-b-napacha», «rabbi-shimon-b-lakish»]
  grind

theorem still_stricter (g : Group) :
    (ordinary «rabbi-yochanan-b-napacha» g ∧
      ¬ mixed «rabbi-yehoshua-b-levi» «shimon-bar-yochai» True g) ↔
    g.complete ∧ ¬ g.eligible := by
  simp [mixed, screen, ordinary]
  grind

theorem no_exception (g : Group) :
    mixed «rabbi-yehoshua-b-levi» «shimon-bar-yochai» False g ↔
    ordinary «rabbi-shimon-b-lakish» g := by
  simp [mixed, screen, ordinary, «rabbi-yochanan-b-napacha», «rabbi-shimon-b-lakish»]

end Talmud.GittinGroup

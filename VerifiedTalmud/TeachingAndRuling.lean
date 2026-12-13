import VerifiedTalmud.Catalog
/-! Keritot 13b:13–20. MODEL: the scope of an argument in a
reported exchange, not a drinking guideline. Restrict the two readings
to the cases in :15. Do not resolve the Eliezer/Elazar variation.
An ordinary lecture here excludes the obvious examples at :19. -/
namespace Talmud.TeachingAndRuling
open Catalog

def accepts (p : Person) (over mixed : Prop) :=
  (p = «rav-aha-of-hutsal» ∧ mixed) ∨ (p = «rav-ashi» ∧ mixed ∧ ¬ over)

theorem direction (x m : Prop) : accepts «rav-ashi» x m → accepts «rav-aha-of-hutsal» x m := by
  simp [accepts,«rav-aha-of-hutsal»,«rav-ashi»]; grind

theorem objection (x m : Prop) :
    (accepts «rav-aha-of-hutsal» x m ∧ ¬ accepts «rav-ashi» x m) ↔ x ∧ m := by
  simp [accepts,«rav-aha-of-hutsal»,«rav-ashi»]; grind

theorem observed (x : Prop) :
    (accepts «rav-aha-of-hutsal» x True ∧ ¬ accepts «rav-ashi» x True) ↔ x := by
  rw [objection]; simp

theorem missing_amount :
    ¬ ∃ f : Prop → Prop, ∀ x m, accepts «rav-ashi» x m ↔ f m := by
  rintro ⟨f,h⟩
  have a := h False True
  have b := h True True
  simp [accepts,«rav-ashi»,«rav-aha-of-hutsal»] at a b
  contradiction

-- Does a session include a nontrivial practical ruling?
def audienceRule (p : Person) (_lecture ruling : Prop) :=
  p = «rabbi-yose-b-yehudah» ∧ ¬ ruling
def practice (p : Person) (lecture ruling : Prop) :=
  p = «rav» ∧ (lecture → ruling)

theorem consistency (l r : Prop) :
    (audienceRule «rabbi-yose-b-yehudah» l r ∧ practice «rav» l r) ↔ ¬ l ∧ ¬ r := by
  simp [audienceRule,practice]; grind

theorem abstract : audienceRule «rabbi-yose-b-yehudah» True False ∧ ¬ practice «rav» True False := by
  simp [audienceRule,practice]

theorem converse (r : Prop → Prop)
    (h : ∀ l, practice «rav» l (r l)) (k : ∀ l, r l → l) :
    ∀ l, audienceRule «rabbi-yose-b-yehudah» l (r l) ↔ ¬ l := by
  intro l
  have a := (h l).2
  have b := k l
  simp [audienceRule]; grind

theorem precise (p : Prop → Prop) :
    (∀ l, practice «rav» l (p l)) ↔
    (∀ l, audienceRule «rabbi-yose-b-yehudah» l (p l) → ¬ l) := by
  simp [practice,audienceRule]; grind

end Talmud.TeachingAndRuling

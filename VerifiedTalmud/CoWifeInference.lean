import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 3:10:2. Rabbi Ḥiyya excludes the wife of two deceased men and Rabbi Meir’s principle extends the impediment to the co-wife.
MODEL: Use the initial explanation alone. Model necessary conditions for eligibility. Subsequent distinctions are not imported.
-/
namespace Talmud.CoWifeInference
open Catalog

def test (v : Person) (two first second : Prop) := (v=«rabbi-chiyya» ∧ (two → ¬first)) ∨ (v=«rabbi-meir» ∧ (¬first → ¬second))

theorem chain (t a b : Prop) (h : test «rabbi-chiyya» t a b) (k : test «rabbi-meir» t a b) :
    (t → ¬b) ∧ (b → a ∧ ¬t) := by
  simp [test,«rabbi-meir»,«rabbi-chiyya»] at * <;> grind

theorem necessary :
    test «rabbi-chiyya» True False True ∧ ¬test «rabbi-meir» True False True := by
  simp [test,«rabbi-meir»,«rabbi-chiyya»] at * <;> grind

end Talmud.CoWifeInference

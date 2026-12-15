import VerifiedTalmud.Catalog
/-! 45a:1. Only the route through this baraita is modeled. Availability requires knowing it and its bearing on the question. Keep the separate question of whether the ruling is true outside the test. -/
namespace Talmud.RavAnanAndAnUnknownBaraita
open Catalog

def words : List String := ["ורב", "ענן", "ברייתא", "לא", "שמיע", "ליה"]

abbrev usable (known relevant : Bool) := known && relevant

def inPassage (p : Person) : Bool :=
  if p = «rav-anan» then decide ((words.drop 0).take 2 = ["ורב", "ענן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-anan» = true ∧
     (words.drop 2).take 4 = ["ברייתא", "לא", "שמיע", "ליה"]) ∧
    (usable false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-anan» = true ∧
     (words.drop 0).take 6 = ["ורב", "ענן", "ברייתא", "לא", "שמיע", "ליה"]) ∧
    (usable true r ≠ usable false r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RavAnanAndAnUnknownBaraita

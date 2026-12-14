import VerifiedTalmud.Catalog
/-! 78a:10. Measure the depth of the pit and the height of its rim in handbreadths. If the two together reach ten, one of them is at least five. -/
namespace Talmud.PitAndRimTen
open Catalog

def words : List String := ["א\"ל", "לא", "שמיע", "לך", "הא", "דאמר", "רבי", "יוחנן", "בור", "וחולייתה", "מצטרף", "לעשרה"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 4 = ["בור", "וחולייתה", "מצטרף", "לעשרה"]) ∧
    (10 ≤ a + b → a < 10 → 0 < b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 7 = ["לא", "שמיע", "לך", "הא", "דאמר", "רבי", "יוחנן"]) ∧
    (10 ≤ a + b → 5 ≤ a ∨ 5 ≤ b) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PitAndRimTen

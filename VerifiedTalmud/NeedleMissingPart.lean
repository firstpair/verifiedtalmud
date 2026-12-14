import VerifiedTalmud.Catalog
/-! 123a:11. The flags record that the eye and the point are present. The question is about a needle missing either one. Only a needle with both parts is whole. The sender, Rava son of Rabba, was not matched to a catalog entry and is not a Lean term. -/
namespace Talmud.NeedleMissingPart
open Catalog

def words : List String := ["מחט", "של", "יד", "ליטול", "בה", "כו':", "שלח", "ליה", "רבא", "בריה", "דרבה", "לרב", "יוסף", "ילמדנו", "רבינו", "מחט", "שניטל", "חררה", "או", "עוקצה", "מהו"]

abbrev whole (eye point : Bool) := eye && point

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 11).take 2 = ["לרב", "יוסף"]) else
  false

theorem textualCase (e p : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 15).take 6 = ["מחט", "שניטל", "חררה", "או", "עוקצה", "מהו"]) ∧
    (whole e p = false ↔ e = false ∨ p = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases p <;> decide

theorem consequence (e p : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 6).take 2 = ["שלח", "ליה"]) ∧
    (whole e p = true ↔ e = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases p <;> decide

end Talmud.NeedleMissingPart

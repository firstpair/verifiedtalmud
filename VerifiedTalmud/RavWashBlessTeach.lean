import VerifiedTalmud.Catalog
/-! 11b:15. Give the washing, the blessing and the teaching ordered times, as the sentence lists them. Read many as at least two. -/
namespace Talmud.RavWashBlessTeach
open Catalog

def words : List String := ["דאמר", "רב", "חייא", "בר", "אשי", "זימנין", "סגיאין", "הוה", "קאימנא", "קמיה", "דרב", "לתנויי", "פרקין", "בספרא", "דבי", "רב", "הוה", "מקדים", "וקא", "משי", "ידיה", "ובריך", "ומתני", "לן", "פרקין."]

def inPassage (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((words.drop 2).take 3 = ["חייא", "בר", "אשי"]) else
  if p = «rav» then decide ((words.drop 9).take 2 = ["קמיה", "דרב"]) else
  false

theorem textualCase (w b t : Nat) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 9 = ["הוה", "מקדים", "וקא", "משי", "ידיה", "ובריך", "ומתני", "לן", "פרקין."]) ∧
    (w < b → b < t → w < t) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 6 = ["זימנין", "סגיאין", "הוה", "קאימנא", "קמיה", "דרב"]) ∧
    (2 ≤ n → n ≠ 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RavWashBlessTeach

import VerifiedTalmud.Catalog
/-! 103b:6. Kinds: 0 burned, 1 most sacred, 2 lesser. To the owners. -/
namespace Talmud.HidesOfOfferings
open Catalog

def words : List String := ["פרים", "הנשרפין", "ושעירים", "הנשרפין", "הן", "ועורותיהן", "[נשרפין]", "עמהן", "חטאת", "ואשם", "וזבחי", "שלמי", "ציבור", "מתנה", "לכהן", "רצו", "מפשיטין", "אותן", "לא", "רצו", "אוכלין", "אותן", "ע\"ג", "עורן", "קדשים", "קלים", "לבעלים", "רצו", "מפשיטין", "אותן", "רצו", "אוכלין", "אותן", "על", "גב", "עורן"]

abbrev hide2803 (kind : Nat) : String := if kind == 0 then "burned" else if kind == 1 then "priest" else "owner"

theorem textualCase  :
    ((words.drop 0).take 8 = ["פרים", "הנשרפין", "ושעירים", "הנשרפין", "הן", "ועורותיהן", "[נשרפין]", "עמהן"]) ∧
    (hide2803 0 = "burned") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 3 = ["קדשים", "קלים", "לבעלים"]) ∧
    (hide2803 2 = "owner" ∧ hide2803 1 = "priest") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HidesOfOfferings

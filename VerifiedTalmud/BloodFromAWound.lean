import VerifiedTalmud.Catalog
/-! 16a:15. The flag says whether from a wound. Pure, per Rabban Shimon ben Gamliel. -/
namespace Talmud.BloodFromAWound
open Catalog

def words : List String := ["לימא", "הני", "תנאי", "בהא", "נמי", "פליגי", "דתניא", "הרואה", "דם", "מחמת", "מכה", "אפילו", "בתוך", "ימי", "נדתה", "טהורה", "דברי", "רשב\"ג"]

abbrev pure3704 (wound : Bool) : Bool := wound

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 17).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 7).take 4 = ["הרואה", "דם", "מחמת", "מכה"]) ∧
    (pure3704 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 11).take 7 = ["אפילו", "בתוך", "ימי", "נדתה", "טהורה", "דברי", "רשב\"ג"]) ∧
    (pure3704 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodFromAWound

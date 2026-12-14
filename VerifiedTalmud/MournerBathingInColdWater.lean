import VerifiedTalmud.Catalog
/-! 13b:5–6. Meat and wine relieve his anxiety; the first flag marks that. Even a finger in hot water, a pleasure that relieves nothing. -/
namespace Talmud.MournerBathingInColdWater
open Catalog

def paragraph5 : List String := ["איכא", "דאמרי", "אמר", "רבא", "אבל", "אסור", "בצונן", "כל", "שבעה", "מאי", "שנא", "מבשר", "ויין", "התם", "לפכוחי", "פחדיה", "הוא", "דעביד"]
def paragraph6 : List String := ["לימא", "מסייע", "ליה", "אין", "הבוגרת", "רשאה", "לנוול", "עצמה", "הא", "נערה", "רשאה", "במאי", "אילימא", "בחמין", "אין", "הבוגרת", "רשאה", "והאמר", "רב", "חסדא", "אבל", "אסור", "להושיט", "אצבעו", "בחמין", "אלא", "לאו", "בצונן", "לא", "אכיחול", "ופירכוס"]

def words : List String := paragraph5 ++ paragraph6
abbrev mournerForbidden (relievesAnxiety pleasure : Bool) := pleasure && !relievesAnxiety

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 2 = ["אמר", "רבא"]) else
  if p = «rav-chisda» then decide ((words.drop 35).take 3 = ["והאמר", "רב", "חסדא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 4).take 5 = ["אבל", "אסור", "בצונן", "כל", "שבעה"]) ∧
    (mournerForbidden r true = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 38).take 5 = ["אבל", "אסור", "להושיט", "אצבעו", "בחמין"]) ∧
    (mournerForbidden false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MournerBathingInColdWater

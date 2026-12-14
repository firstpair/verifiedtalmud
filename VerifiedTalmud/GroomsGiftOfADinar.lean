import VerifiedTalmud.Catalog
/-! 146a:4–5. A dinar exactly; less than a dinar is not covered. The mishna speaks of eating; drinking is the question, so the mishna’s words cover it only if the first flag holds. -/
namespace Talmud.GroomsGiftOfADinar
open Catalog

def paragraph4 : List String := ["גמ׳", "אמר", "רבא", "דוקא", "דינר", "אבל", "פחות", "מדינר", "לא", "פשיטא", "דינר", "תנן", "מהו", "דתימא", "הוא", "הדין", "דאפילו", "פחות", "מדינר", "והאי", "דקתני", "דינר", "אורחא", "דמילתא", "קתני", "קא", "משמע", "לן"]
def paragraph5 : List String := ["אכל", "תנן", "שתה", "מאי", "הוא", "תנן", "שלוחו", "מאי", "שם", "תנן", "שגר", "לו", "מאי"]

def words : List String := paragraph4 ++ paragraph5
abbrev bigEnough (dinars : Nat) : Bool := decide (1 ≤ dinars)
abbrev coveredByMishna (ate drank : Bool) := ate

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 3 = ["אמר", "רבא", "דוקא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 3).take 6 = ["דוקא", "דינר", "אבל", "פחות", "מדינר", "לא"]) ∧
    (bigEnough 1 = true ∧ bigEnough 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 28).take 4 = ["אכל", "תנן", "שתה", "מאי"]) ∧
    (coveredByMishna false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.GroomsGiftOfADinar

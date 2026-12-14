import VerifiedTalmud.Catalog
/-! 30a:2–3. The first flag says the day is a Festival; the second that one can change the manner of carrying. The baraita permits the usual manner when a change is impossible. Rava instituted a change of manner on the Festival (pitchfork, pole, hand-pole, scarf) for anyone able to make it, so on a Festival the usual manner is allowed only when no change is possible. -/
namespace Talmud.MechozaCarryingModifications
open Catalog

def paragraph2 : List String := ["גמ׳", "תנא", "אם", "אי", "אפשר", "לשנות", "מותר"]
def paragraph3 : List String := ["אתקין", "רבא", "במחוזא", "דדרו", "בדוחקא", "לדרו", "ברגלא", "דדרו", "ברגלא", "לדרו", "באגרא", "דדרו", "באגרא", "לדרו", "באכפא", "דדרו", "באכפא", "נפרוס", "סודרא", "עלויה", "ואם", "לא", "אפשר", "שרי", "דאמר", "מר", "אם", "א\"א", "לשנות", "מותר"]

def words : List String := paragraph2 ++ paragraph3
abbrev carryAsUsual (festival canModify : Bool) : Bool := !festival || !canModify

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 7).take 3 = ["אתקין", "רבא", "במחוזא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 5 = ["אם", "אי", "אפשר", "לשנות", "מותר"]) ∧
    (carryAsUsual f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 3 = ["אתקין", "רבא", "במחוזא"]) ∧
    (carryAsUsual true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MechozaCarryingModifications

import VerifiedTalmud.Catalog
/-! 26a:15–16. It cannot be redeemed to be as it was, an ancestral field, but it can be redeemed to be like a purchased field; the flags mark those two statuses. When it leaves the hand of another, it passes to the priests at the Jubilee; the first flag marks that it leaves another’s hand. -/
namespace Talmud.AnymoreAndLeavingAnothersHand
open Catalog

def paragraph15 : List String := ["ואי", "כתב", "רחמנא", "לא", "יגאל", "ולא", "כתב", "עוד", "הוה", "אמינא", "לא", "תיפרוק", "כלל", "כתב", "רחמנא", "עוד", "לכמות", "שהיתה", "אינה", "נגאלת", "אבל", "נגאלת", "שתהא", "לפניו", "כשדה", "מקנה"]
def paragraph16 : List String := ["מאי", "הוי", "עלה", "אמר", "רבא", "אמר", "קרא", "והיה", "השדה", "בצאתו", "ביובל", "בצאתו", "מיד", "אחר"]

def words : List String := paragraph15 ++ paragraph16
abbrev redeemable (asBefore asPurchased : Bool) : Bool := !asBefore && asPurchased
abbrev toPriests (leavesOther jubilee : Bool) : Bool := leavesOther && jubilee

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 30).take 1 = ["רבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 16).take 10 = ["לכמות", "שהיתה", "אינה", "נגאלת", "אבל", "נגאלת", "שתהא", "לפניו", "כשדה", "מקנה"]) ∧
    (redeemable true p = false ∧ redeemable false true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 37).take 3 = ["בצאתו", "מיד", "אחר"]) ∧
    (toPriests l true = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.AnymoreAndLeavingAnothersHand

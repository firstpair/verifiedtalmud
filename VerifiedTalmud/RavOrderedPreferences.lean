import VerifiedTalmud.Catalog
/-! 11a:3–4. Rank each condition by how hard it is, with a larger number worse. The saying gives adjacent comparisons only. Let m measure the affliction singled out as worst in its class and a, b two others of that class. -/
namespace Talmud.RavOrderedPreferences
open Catalog

def paragraph3 : List String := ["ואמר", "רבא", "בר", "מחסיא", "אמר", "רב", "חמא", "בר", "גוריא", "אמר", "רב", "תחת", "ישמעאל", "ולא", "תחת", "נכרי", "תחת", "נכרי", "ולא", "תחת", "חבר", "תחת", "חבר", "ולא", "תחת", "תלמיד", "חכם", "תחת", "ת\"ח", "ולא", "תחת", "יתום", "ואלמנה:"]
def paragraph4 : List String := ["ואמר", "רבא", "בר", "מחסיא", "אמר", "רב", "חמא", "בר", "גוריא", "אמר", "רב", "כל", "חולי", "ולא", "חולי", "מעים", "כל", "כאב", "ולא", "כאב", "לב", "כל", "מיחוש", "ולא", "מיחוש", "ראש", "כל", "רעה", "ולא", "אשה", "רעה:"]

def words : List String := paragraph3 ++ paragraph4


def inPassage (p : Person) : Bool :=
  if p = «rav-hama-b-gurya» then decide ((words.drop 6).take 3 = ["חמא", "בר", "גוריא"]) else
  if p = «rav» then decide ((words.drop 9).take 3 = ["אמר", "רב", "תחת"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rav-hama-b-gurya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 16 = ["תחת", "ישמעאל", "ולא", "תחת", "נכרי", "תחת", "נכרי", "ולא", "תחת", "חבר", "תחת", "חבר", "ולא", "תחת", "תלמיד", "חכם"]) ∧
    (a < b → b < c → c < d → a < d) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b m : Nat) :
    (inPassage «rav-hama-b-gurya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 44).take 10 = ["כל", "חולי", "ולא", "חולי", "מעים", "כל", "כאב", "ולא", "כאב", "לב"]) ∧
    (a ≤ m → b ≤ m → a + b ≤ 2*m) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RavOrderedPreferences

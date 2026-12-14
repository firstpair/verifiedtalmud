import VerifiedTalmud.Catalog
/-! 11a:15–16. Count the fingertips, the sides and the two hands brought together. A true flag means proper placing inside the vessel is required, not merely being within it. The question is left unresolved. -/
namespace Talmud.PappaHandfulQuestions
open Catalog

def paragraph15 : List String := ["אמר", "רב", "פפא", "פשיטא", "לי", "מלא", "חפניו", "כדחפני", "אינשי", "בעי", "רב", "פפא", "חפן", "בראשי", "אצבעותיו", "מהו", "מן", "הצדדין", "מהו", "חפן", "בזו", "ובזו", "וקרבן", "זו", "אצל", "זו", "מהו", "תיקו"]
def paragraph16 : List String := ["בעי", "רב", "פפא", "דבקיה", "לקומץ", "בדפניה", "דמנא", "מאי", "תוך", "כלי", "בעינן", "והאיכא", "או", "דלמא", "הנחה", "בתוכו", "בעינן", "וליכא", "תיקו"]

def words : List String := paragraph15 ++ paragraph16
abbrev valid (needsPlacing : Bool) := !needsPlacing

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 12).take 16 = ["חפן", "בראשי", "אצבעותיו", "מהו", "מן", "הצדדין", "מהו", "חפן", "בזו", "ובזו", "וקרבן", "זו", "אצל", "זו", "מהו", "תיקו"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 36).take 10 = ["תוך", "כלי", "בעינן", "והאיכא", "או", "דלמא", "הנחה", "בתוכו", "בעינן", "וליכא"]) ∧
    (valid n = true ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.PappaHandfulQuestions

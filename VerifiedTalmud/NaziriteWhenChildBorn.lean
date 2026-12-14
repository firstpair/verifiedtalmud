import VerifiedTalmud.Catalog
/-! 13a:3–4. The flag records that the condition named in the vow was met. The Gemara rejects a narrower reading that would require a child of recognised standing. -/
namespace Talmud.NaziriteWhenChildBorn
open Catalog

def paragraph3 : List String := ["גמ׳", "האי", "מאי", "למימרא", "משום", "סיפא", "בת", "טומטום", "ואנדרוגינוס", "אינו", "נזיר", "פשיטא", "מהו", "דתימא", "לכשאבנה", "הוא", "דקאמר", "קמ\"ל", "דלא:"]
def paragraph4 : List String := ["ואם", "אמר", "כשיהיה", "לי", "ולד", "כו':", "פשיטא", "מהו", "דתימא", "ולד", "דמיחשב", "ביני", "אינשי", "בעינן", "קמ\"ל:"]

def words : List String := paragraph3 ++ paragraph4
abbrev vowTakes (childBorn : Bool) := childBorn

theorem textualCase (p : Bool) :
    ((words.drop 6).take 5 = ["בת", "טומטום", "ואנדרוגינוס", "אינו", "נזיר"]) ∧
    (vowTakes false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (c : Bool) :
    ((words.drop 26).take 7 = ["מהו", "דתימא", "ולד", "דמיחשב", "ביני", "אינשי", "בעינן"]) ∧
    (vowTakes c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.NaziriteWhenChildBorn

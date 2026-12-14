import VerifiedTalmud.Catalog
/-! 90b:22–23. She counts seven days, immerses on the night after the seventh, and becomes fit at the following sunset, on the eighth. The first flag marks immersion before that day; she immerses only on the night after the seventh, so the second flag, a sunset that would complete her purity, does not help. -/
namespace Talmud.MenstruantOnTheEighthDay
open Catalog

def paragraph22 : List String := ["רבינא", "אמר", "נדה", "תנא", "קמיה", "והנדה", "שוחטין", "עליה", "בשביעי"]
def paragraph23 : List String := ["א\"ל", "נדה", "בשביעי", "מי", "חזיא", "אפי'", "למאן", "דאמר", "שוחטין", "וזורקין", "על", "טמא", "שרץ", "דחזי", "לאורתא", "נדה", "לאורתא", "דשביעי", "הוא", "דטבלה", "עד", "שמיני", "דעבדה", "הערב", "שמש", "לא", "חזיא", "אלא", "אימא", "בשמיני"]

def words : List String := paragraph22 ++ paragraph23
abbrev slaughterDay (daysCounted : Nat) : Nat := daysCounted + 1
abbrev fitThatDay (immersedBefore sunsetAfter : Bool) := immersedBefore && sunsetAfter

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 3 = ["רבינא", "אמר", "נדה"]) else
  false

theorem textualCase (s : Nat) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 36).take 3 = ["אלא", "אימא", "בשמיני"]) ∧
    (s = 7 → slaughterDay s = 8) := by
  refine ⟨by decide, ?_⟩
  unfold slaughterDay
  omega

theorem consequence (s : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 24).take 5 = ["נדה", "לאורתא", "דשביעי", "הוא", "דטבלה"]) ∧
    (fitThatDay false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MenstruantOnTheEighthDay

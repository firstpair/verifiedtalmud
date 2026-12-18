import VerifiedTalmud.Catalog
/-! 59b:1–4. Count the eleven listed mnemonic terms as separate points. The competing list at Menachot 59a:27–28 gives six. Require a strict lead. The final appeal to the word for an individual favors the offering of priests. Model that textual reason as decisive when accepted. -/
namespace Talmud.CountingTheAnalogiesForTheTwoLoaves
open Catalog

def paragraph1 : List String := ["שתי", "הלחם", "הוה", "ליה", "לרבויי", "שכן", "ציבור", "חובה", "טמיא", "דאכל"]
def paragraph2 : List String := ["פיגולא", "בשבתא", "מתיר", "תנופה", "בארץ"]
def paragraph3 : List String := ["בזמן", "חדש", "והני", "נפישן"]
def paragraph4 : List String := ["מסתברא", "נפש:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev count1904 := (paragraph1.drop 6).length + paragraph2.length + (paragraph3.take 2).length
abbrev preferred1904 (individualText : Bool) (support rival : Nat) := !individualText && decide (rival < support)

theorem textualCase (n : Nat) :
    ((words.drop 0).take 5 = ["שתי", "הלחם", "הוה", "ליה", "לרבויי"] ∧
     (words.drop 6).take 4 = ["ציבור", "חובה", "טמיא", "דאכל"] ∧
     (words.drop 10).take 5 = ["פיגולא", "בשבתא", "מתיר", "תנופה", "בארץ"] ∧
     (words.drop 15).take 4 = ["בזמן", "חדש", "והני", "נפישן"]) ∧
    (count1904 = 11 ∧ (6 < count1904 - n ↔ n ≤ 4)) := by
  refine ⟨by decide, ?_⟩
  have h : count1904 = 11 := by decide
  omega

theorem consequence (t : Bool) :
    ((words.drop 17).take 2 = ["והני", "נפישן"] ∧
     (words.drop 19).take 2 = ["מסתברא", "נפש:"]) ∧
    (preferred1904 t count1904 6 = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.CountingTheAnalogiesForTheTwoLoaves

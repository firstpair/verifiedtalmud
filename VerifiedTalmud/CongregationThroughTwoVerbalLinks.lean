import VerifiedTalmud.Catalog
/-! 23b:7–9. Model proof availability through the two links in sequence. Missing a link leaves this derivation incomplete. The funeral observance rests on decorum. Use the full chain for public sanctification. -/
namespace Talmud.CongregationThroughTwoVerbalLinks
open Catalog

def paragraph7 : List String := ["מאי", "משמע", "דתני", "ר'", "חייא", "אתיא", "תוך", "תוך", "כתיב", "הכא", "ונקדשתי", "בתוך", "בני", "ישראל", "וכתיב", "התם", "(במדבר", "טז,", "כא)", "הבדלו", "מתוך", "העדה"]
def paragraph8 : List String := ["ואתיא", "עדה", "עדה", "דכתיב", "התם", "(במדבר", "יד,", "כז)", "עד", "מתי", "לעדה", "הרעה", "הזאת", "מה", "להלן", "עשרה", "אף", "כאן", "עשרה:"]
def paragraph9 : List String := ["ואין", "עושין", "מעמד", "ומושב", "פחות", "מעשרה:", "כיון", "דבעי", "למימר", "עמדו", "יקרים", "עמודו", "שבו", "יקרים", "שבו", "בציר", "מעשרה", "לאו", "אורח", "ארעא:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev quorum (among assembly : Bool) (n : Nat) := among = true ∧ assembly = true ∧ 10 ≤ n
abbrev funeralGroup (n : Nat) := 10 ≤ n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 3).take 2 = ["ר'", "חייא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 5).take 3 = ["אתיא", "תוך", "תוך"] ∧
     (words.drop 22).take 3 = ["ואתיא", "עדה", "עדה"] ∧
     (words.drop 35).take 6 = ["מה", "להלן", "עשרה", "אף", "כאן", "עשרה:"]) ∧
    (quorum a b 10 ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 41).take 6 = ["ואין", "עושין", "מעמד", "ומושב", "פחות", "מעשרה:"] ∧
     (words.drop 56).take 5 = ["בציר", "מעשרה", "לאו", "אורח", "ארעא:"]) ∧
    (¬ funeralGroup n ∧ quorum true true (n+1) ↔ n = 9) := by
  refine ⟨by decide, ?_⟩
  simp [quorum, funeralGroup] <;> omega

end Talmud.CongregationThroughTwoVerbalLinks

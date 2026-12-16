import VerifiedTalmud.Catalog
/-! 49b:4–7. Two daily lambs for Shabbat and two festival days require six. This calculation concerns the daily offerings alone. In the answer attributed to Ben Bag Bag the inspection lead time is a separate condition. The count alone cannot decide priority during a shortage. -/
namespace Talmud.SixInspectedLambsAndFourDays
open Catalog

def paragraph4 : List String := ["ת\"ש", "אין", "פוחתין", "מששה", "טלאים", "המבוקרין", "בלשכת", "הטלאים", "כדי", "לשבת", "ולשני", "ימים", "טובים", "של", "ראש", "השנה"]
def paragraph5 : List String := ["היכי", "דמי", "אילימ'", "דאית", "ליה", "תמידין", "ומוספין", "טובא", "הוו"]
def paragraph6 : List String := ["אלא", "לאו", "דלית", "ליה", "ושמע", "מינה", "תמידין", "עדיפי"]
def paragraph7 : List String := ["לא", "לעולם", "דאית", "ליה", "והכי", "קא", "אמר", "אין", "פוחתין", "מששה", "טלאים", "המבוקרין", "בלשכת", "הטלאים", "ד'", "ימים", "קודם", "שחיטה", "ומני", "בן", "בג", "בג", "היא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev ready127 (stock leadDays : Nat) := 6 ≤ stock ∧ 4 ≤ leadDays

def inPassage (p : Person) : Bool :=
  if p = «yochanan-ben-bag-bag» then decide ((words.drop 52).take 3 = ["בן", "בג", "בג"]) else
  false

theorem textualCase  :
    (inPassage «yochanan-ben-bag-bag» = true ∧
     (words.drop 1).take 7 = ["אין", "פוחתין", "מששה", "טלאים", "המבוקרין", "בלשכת", "הטלאים"] ∧
     (words.drop 8).take 8 = ["כדי", "לשבת", "ולשני", "ימים", "טובים", "של", "ראש", "השנה"]) ∧
    (2 * (1 + 2) = 6 ∧ ready127 6 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s d : Nat) :
    (inPassage «yochanan-ben-bag-bag» = true ∧
     (words.drop 40).take 11 = ["אין", "פוחתין", "מששה", "טלאים", "המבוקרין", "בלשכת", "הטלאים", "ד'", "ימים", "קודם", "שחיטה"] ∧
     (words.drop 51).take 5 = ["ומני", "בן", "בג", "בג", "היא"]) ∧
    (6 ≤ s → (ready127 s d ↔ 4 ≤ d)) := by
  refine ⟨by decide, ?_⟩
  unfold ready127
  omega

end Talmud.SixInspectedLambsAndFourDays

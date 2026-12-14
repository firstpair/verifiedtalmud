import VerifiedTalmud.Catalog
/-! 141a:13–14. The flag records that the bird was taken with the intention of sending it away. The following line weighs one positive command against another. The comparison here keeps the one condition. -/
namespace Talmud.SendingTheMotherBird
open Catalog

def paragraph13 : List String := ["אלא", "אמר", "מר", "בר", "רב", "אשי", "כגון", "שנטלה", "על", "מנת", "לשלח", "דלאו", "ליכא", "עשה", "הוא", "דאיכא", "וליתי", "עשה", "ולידחי", "עשה"]
def paragraph14 : List String := ["מאי", "אולמיה", "דהאי", "עשה", "מהאי", "עשה", "סלקא", "דעתך", "הואיל", "ואמר", "מר", "גדול", "שלום", "שבין", "איש", "לאשתו", "שהרי", "אמרה", "תורה", "שמו", "של", "הקב\"ה", "שנכתב", "בקדושה", "ימחה", "על", "המים"]

def words : List String := paragraph13 ++ paragraph14
abbrev onlyPositive (tookToSend : Bool) := tookToSend

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((words.drop 2).take 4 = ["מר", "בר", "רב", "אשי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 6).take 10 = ["כגון", "שנטלה", "על", "מנת", "לשלח", "דלאו", "ליכא", "עשה", "הוא", "דאיכא"]) ∧
    (onlyPositive t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a b : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 31).take 5 = ["גדול", "שלום", "שבין", "איש", "לאשתו"]) ∧
    (onlyPositive a ≠ onlyPositive b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SendingTheMotherBird

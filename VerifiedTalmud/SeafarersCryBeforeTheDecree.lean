import VerifiedTalmud.Catalog
/-! 17b:14–15. If they cried out before the decree they are answered; after it, not. The first flag is that they cried out; the second that it was before the decree. They cry out to the Lord in their distress. The first flag is crying out; the second that it is before the decree. -/
namespace Talmud.SeafarersCryBeforeTheDecree
open Catalog

def paragraph14 : List String := ["ת\"ש", "(תהלים", "קז,", "כג)", "יורדי", "הים", "באניות", "עושי", "מלאכה", "במים", "רבים", "המה", "ראו", "מעשי", "ה'", "וגו'", "ויאמר", "ויעמד", "רוח", "סערה", "ותרומם", "גליו", "יחוגו", "וינועו", "כשכור", "וגו'", "ויצעקו", "אל", "ה'", "בצר", "להם", "וגו'", "יודו", "לה'", "חסדו", "וגו'"]
def paragraph15 : List String := ["עשה", "להן", "סימניות", "כאכין", "ורקין", "שבתורה", "לומר", "לך", "צעקו", "קודם", "גזר", "דין", "נענין", "צעקו", "לאחר", "גזר", "דין", "אינן", "נענין"]

def words : List String := paragraph14 ++ paragraph15
abbrev answered (criedOut beforeDecree : Bool) : Bool := criedOut && beforeDecree
abbrev markers : Nat := 7

theorem textualCase (c : Bool) :
    ((words.drop 44).take 5 = ["צעקו", "קודם", "גזר", "דין", "נענין"]) ∧
    (answered true true = true ∧ answered c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (b : Bool) :
    ((words.drop 26).take 5 = ["ויצעקו", "אל", "ה'", "בצר", "להם"]) ∧
    (answered true true = true ∧ answered false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SeafarersCryBeforeTheDecree

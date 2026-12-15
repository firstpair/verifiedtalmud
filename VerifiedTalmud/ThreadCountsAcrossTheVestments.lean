import VerifiedTalmud.Catalog
/-! 71b:5–6. Use strands per composite thread. The equalities compare counts without specifying weaving techniques. Hold the number of breastplate threads fixed on both sides and count constituent strands. -/
namespace Talmud.ThreadCountsAcrossTheVestments
open Catalog

def paragraph5 : List String := ["גמ׳", "ת\"ר", "דברים", "שנאמר", "בהן", "שש", "חוטן", "כפול", "ששה", "משזר", "שמונה", "מעיל", "שנים", "עשר", "פרוכת", "עשרים", "וארבעה", "חושן", "ואפוד", "עשרים", "ושמונה"]
def paragraph6 : List String := ["חוטן", "כפול", "ששה", "מנא", "לן", "דאמר", "קרא", "(שמות", "לט,", "א)", "ויעשו", "את", "הכתנת", "שש", "ואת", "המצנפת", "שש", "ואת", "פארי", "המגבעות", "שש", "ואת", "מכנסי", "הבד", "שש", "משזר", "חמשה", "קראי", "כתיבי", "חד", "לגופיה", "דכיתנא", "ניהוו", "וחד", "שיהא", "חוטן", "כפול", "ששה", "וחד", "שיהיו", "שזורין", "וחד", "לשאר", "בגדים", "שלא", "נאמר", "בהן", "שש", "וחד", "לעכב"]

def words : List String := paragraph5 ++ paragraph6
abbrev robe := 12
abbrev curtain := 24
abbrev breastplate := 28
abbrev strands (r c b : Nat) := robe*r + curtain*c + breastplate*b

theorem textualCase  :
    ((words.drop 5).take 16 = ["שש", "חוטן", "כפול", "ששה", "משזר", "שמונה", "מעיל", "שנים", "עשר", "פרוכת", "עשרים", "וארבעה", "חושן", "ואפוד", "עשרים", "ושמונה"]) ∧
    (robe = 2*6 ∧ curtain = 2*robe ∧ breastplate = 2*robe + 4 ∧ curtain = 3*8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r c b : Nat) :
    ((words.drop 11).take 10 = ["מעיל", "שנים", "עשר", "פרוכת", "עשרים", "וארבעה", "חושן", "ואפוד", "עשרים", "ושמונה"]) ∧
    (strands r 0 b = strands 0 c b ↔ r = 2*c) := by
  refine ⟨by decide, ?_⟩
  unfold strands robe curtain breastplate; omega

end Talmud.ThreadCountsAcrossTheVestments

import VerifiedTalmud.Catalog
/-! 28b:9–11. The first flag marks the Temple treasurer rather than a private buyer; the second marks payment and the third marks pulling the animal. The first flag marks the Temple rather than a private person; the second marks the spoken words. For a private person, words alone do not transfer. -/
namespace Talmud.TempleAcquiresByMoneyOrWord
open Catalog

def paragraph9 : List String := ["מתני׳", "רשות", "הגבוה", "בכסף", "ורשות", "ההדיוט", "בחזקה", "אמירתו", "לגבוה", "כמסירתו", "להדיוט:"]
def paragraph10 : List String := ["גמ׳", "ת\"ר", "כיצד", "רשות", "הגבוה", "בכסף", "גיזבר", "שנתן", "מעות", "בבהמה", "אפי'", "בהמה", "בסוף", "העולם", "קנה", "ובהדיוט", "לא", "קנה", "עד", "שימשוך"]
def paragraph11 : List String := ["כיצד", "אמירתו", "לגבוה", "כמסירתו", "להדיוט", "האומר", "שור", "זה", "עולה", "בית", "זה", "הקדש", "אפי'", "בסוף", "העולם", "קנה", "בהדיוט", "לא", "קנה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev acquires (temple paidMoney pulled : Bool) : Bool := if temple then paidMoney else pulled
abbrev byWord (temple saidIt : Bool) : Bool := temple && saidIt

theorem textualCase (m p : Bool) :
    ((words.drop 17).take 4 = ["גיזבר", "שנתן", "מעות", "בבהמה"]) ∧
    (acquires true m p = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

theorem consequence (t : Bool) :
    ((words.drop 37).take 6 = ["שור", "זה", "עולה", "בית", "זה", "הקדש"]) ∧
    (byWord t true = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TempleAcquiresByMoneyOrWord

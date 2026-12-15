import VerifiedTalmud.Catalog
/-! 51b:13–15. Record burning entirely and forbidding consumption in that order. False means unstated at this stage. Each offering inherits the other command through the shared word. -/
namespace Talmud.WhollyAsAReciprocalAnalogy
open Catalog

def paragraph13 : List String := ["כליל", "תקטר", "למה", "לי", "מיבעי", "ליה", "לכדתניא", "אין", "לי", "אלא", "עליונה", "מנחת", "כ\"ג", "בכליל", "תקטר", "ותחתונה", "מנחת", "כהן", "הדיוט", "בלא", "תאכל"]
def paragraph14 : List String := ["מנין", "ליתן", "את", "האמור", "של", "זה", "בזה", "ואת", "האמור", "של", "זה", "בזה", "ת\"ל", "כליל", "כליל", "לגזירה", "שוה", "נאמר", "כאן", "כליל", "ונאמר", "להלן", "כליל"]
def paragraph15 : List String := ["מה", "כאן", "בכליל", "תקטר", "אף", "להלן", "בכליל", "תקטר", "ומה", "להלן", "ליתן", "לא", "תעשה", "על", "אכילתו", "אף", "כאן", "ליתן", "לא", "תעשה", "על", "אכילתה"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev duties (high analogy : Bool) := (high || analogy, !high || analogy)

theorem textualCase  :
    ((words.drop 11).take 10 = ["מנחת", "כ\"ג", "בכליל", "תקטר", "ותחתונה", "מנחת", "כהן", "הדיוט", "בלא", "תאכל"]) ∧
    (duties true false = (true,false) ∧ duties false false = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    ((words.drop 34).take 4 = ["כליל", "כליל", "לגזירה", "שוה"] ∧
     (words.drop 44).take 8 = ["מה", "כאן", "בכליל", "תקטר", "אף", "להלן", "בכליל", "תקטר"] ∧
     (words.drop 59).take 7 = ["אף", "כאן", "ליתן", "לא", "תעשה", "על", "אכילתה"]) ∧
    (duties h true = (true,true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.WhollyAsAReciprocalAnalogy

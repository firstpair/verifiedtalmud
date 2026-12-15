import VerifiedTalmud.Catalog
/-! 74a:18–21. Record explicit whole burning and the prohibition of eating in order. False denotes silence in that clause alone. Use the shared word to transfer the rule missing on each side. -/
namespace Talmud.TransferringBothRulesOfKalil
open Catalog

def paragraph18 : List String := ["ורבנן", "האי", "כל", "מנחת", "כהן", "כליל", "תהיה", "לא", "תאכל", "מאי", "עבדי", "ליה"]
def paragraph19 : List String := ["מיבעי", "להו", "לכדתניא", "אין", "לי", "אלא", "עליונה", "בכליל", "תקטר", "ותחתונה", "בלא", "תאכל"]
def paragraph20 : List String := ["מנין", "ליתן", "את", "האמור", "של", "זה", "בזה", "ואת", "האמור", "של", "זה", "בזה", "תלמוד", "לאמר", "כליל", "כליל", "לגזירה", "שוה", "נאמר", "כאן", "כליל", "ונאמר", "להלן", "כליל"]
def paragraph21 : List String := ["מה", "להלן", "בכליל", "תקטר", "אף", "כאן", "בכליל", "תקטר", "ומה", "כאן", "ליתן", "לא", "תעשה", "על", "אכילתו", "אף", "להלן", "ליתן", "לא", "תעשה", "על", "אכילתו"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21
abbrev duties (upper transfer : Bool) := (upper || transfer, !upper || transfer)

theorem textualCase (u : Bool) :
    ((words.drop 15).take 9 = ["אין", "לי", "אלא", "עליונה", "בכליל", "תקטר", "ותחתונה", "בלא", "תאכל"]) ∧
    ((duties u false).1 ≠ (duties u false).2) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    ((words.drop 38).take 4 = ["כליל", "כליל", "לגזירה", "שוה"] ∧
     (words.drop 48).take 8 = ["מה", "להלן", "בכליל", "תקטר", "אף", "כאן", "בכליל", "תקטר"] ∧
     (words.drop 63).take 7 = ["אף", "להלן", "ליתן", "לא", "תעשה", "על", "אכילתו"]) ∧
    (duties u true = (true,true) ∧ duties u true ≠ duties u false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.TransferringBothRulesOfKalil

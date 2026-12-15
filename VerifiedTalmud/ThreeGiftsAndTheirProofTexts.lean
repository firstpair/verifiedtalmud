import VerifiedTalmud.Catalog
/-! 5a:21–23. Model the proof from juxtaposition. Require both the discipline clause and the following promise of entry. Track presence of the cited evidence for Torah and the world to come separately from the land pair. -/
namespace Talmud.ThreeGiftsAndTheirProofTexts
open Catalog

def paragraph21 : List String := ["תורה", "מנין", "שנאמר", "אשרי", "הגבר", "אשר", "תיסרנו", "יה", "ומתורתך", "תלמדנו"]
def paragraph22 : List String := ["ארץ", "ישראל", "דכתיב", "(דברים", "ח,", "ה)", "כי", "כאשר", "ייסר", "איש", "את", "בנו", "ה'", "אלהיך", "מיסרך", "וכתיב", "בתריה", "כי", "ה'", "אלהיך", "מביאך", "אל", "ארץ", "טובה"]
def paragraph23 : List String := ["העולם", "הבא", "דכתיב", "(משלי", "ו,", "כג)", "כי", "נר", "מצוה", "ותורה", "אור", "ודרך", "חיים", "תוכחות", "מוסר."]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
abbrev landLink (discipline entry : Bool) := discipline && entry
abbrev completeEvidence (torah discipline entry future : Bool) := torah && landLink discipline entry && future

theorem textualCase (d : Bool) :
    ((words.drop 10).take 3 = ["ארץ", "ישראל", "דכתיב"] ∧
     (words.drop 25).take 2 = ["וכתיב", "בתריה"] ∧
     (words.drop 31).take 3 = ["אל", "ארץ", "טובה"]) ∧
    (landLink d (!d) = false ∧ landLink d true = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (t f : Bool) :
    ((words.drop 0).take 2 = ["תורה", "מנין"] ∧
     (words.drop 10).take 3 = ["ארץ", "ישראל", "דכתיב"] ∧
     (words.drop 34).take 3 = ["העולם", "הבא", "דכתיב"]) ∧
    (completeEvidence t true true f ≠ completeEvidence t true false f ↔ t = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

end Talmud.ThreeGiftsAndTheirProofTexts

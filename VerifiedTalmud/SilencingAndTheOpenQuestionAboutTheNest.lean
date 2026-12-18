import VerifiedTalmud.Catalog
/-! 25a:1–3. The pair records silencing and express rebuke among five cases. The mistranslation is the rendering of the Molekh verse. Exclude the separate opening characterization of heresy. The passage explains the appearance of two authorities and the exclusion of bad fortune. Stop at its question about the nest. -/
namespace Talmud.SilencingAndTheOpenQuestionAboutTheNest
open Catalog

def paragraph1 : List String := ["יברכוך", "טובים", "הרי", "זו", "דרך", "המינות", "על", "קן", "צפור", "יגיעו", "רחמיך", "ועל", "טוב", "יזכר", "שמך", "מודים", "מודים", "משתקין", "אותו"]
def paragraph2 : List String := ["המכנה", "בעריות", "משתקין", "אותו", "האומר", "(ויקרא", "יח,", "כא)", "ומזרעך", "לא", "תתן", "להעביר", "למולך", "לא", "תתן", "לאעברא", "בארמיותא", "משתקין", "אותו", "בנזיפה:"]
def paragraph3 : List String := ["גמ׳", "בשלמא", "מודים", "מודים", "דמיחזי", "כשתי", "רשויות", "ועל", "טוב", "יזכר", "שמך", "נמי", "דמשמע", "על", "טוב", "אין", "ועל", "רע", "לא", "ותנן", "חייב", "אדם", "לברך", "על", "הרעה", "כשם", "שהוא", "מברך", "על", "הטובה", "אלא", "על", "קן", "צפור", "יגיעו", "רחמיך", "מ\"ט"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
inductive Formula1523 where | nest | good | twice | euphemism | mistranslation deriving DecidableEq
abbrev response1523 (f : Formula1523) := (true, decide (f = .mistranslation))
abbrev explained1523 (f : Formula1523) := f = .good ∨ f = .twice

theorem textualCase (f : Formula1523) :
    ((words.drop 6).take 13 = ["על", "קן", "צפור", "יגיעו", "רחמיך", "ועל", "טוב", "יזכר", "שמך", "מודים", "מודים", "משתקין", "אותו"] ∧
     (words.drop 19).take 4 = ["המכנה", "בעריות", "משתקין", "אותו"] ∧
     (words.drop 36).take 3 = ["משתקין", "אותו", "בנזיפה:"]) ∧
    ((response1523 f).1 = true ∧ ((response1523 f).2 = true ↔ f = .mistranslation)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Formula1523) :
    ((words.drop 41).take 5 = ["מודים", "מודים", "דמיחזי", "כשתי", "רשויות"] ∧
     (words.drop 52).take 6 = ["על", "טוב", "אין", "ועל", "רע", "לא"] ∧
     (words.drop 69).take 7 = ["אלא", "על", "קן", "צפור", "יגיעו", "רחמיך", "מ\"ט"]) ∧
    ((f = .nest ∨ f = .good ∨ f = .twice) ∧ ¬ explained1523 f ↔ f = .nest) := by
  refine ⟨by decide, ?_⟩
  unfold explained1523; cases f <;> decide

end Talmud.SilencingAndTheOpenQuestionAboutTheNest

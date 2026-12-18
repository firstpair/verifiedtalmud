import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 22b:2–4. The father presents two cases. Red shells in the first contrast with red hairs in the second. Both reports end with the same water test and the same conditional impurity ruling upon dissolution. -/
namespace Talmud.TwoReportsFromTivinToYavne
open Catalog

def paragraph2 : List String := ["ומי", "איכא", "כי", "האי", "גוונא", "אין", "והתניא", "א\"ר", "אלעזר", "בר'", "צדוק", "שני", "מעשים", "העלה", "אבא", "מטבעין", "ליבנה"]
def paragraph3 : List String := ["מעשה", "באשה", "שהיתה", "מפלת", "כמין", "קליפות", "אדומות", "ובאו", "ושאלו", "את", "אבא", "ואבא", "שאל", "לחכמים", "וחכמים", "שאלו", "לרופאים", "ואמרו", "להם", "אשה", "זו", "מכה", "יש", "לה", "בתוך", "מעיה", "שממנה", "מפלת", "כמין", "קליפות", "תטיל", "למים", "אם", "נמוחו", "טמאה"]
def paragraph4 : List String := ["ושוב", "מעשה", "באשה", "שהיתה", "מפלת", "כמין", "שערות", "אדומות", "ובאה", "ושאלה", "את", "אבא", "ואבא", "שאל", "לחכמים", "וחכמים", "לרופאים", "ואמרו", "להם", "שומא", "יש", "לה", "בתוך", "מעיה", "שממנה", "מפלת", "כמין", "שערות", "אדומות", "תטיל", "למים", "אם", "נמוחו", "טמאה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev shell134 := paragraph3.drop (paragraph3.length - 5)
abbrev hair134 := paragraph4.drop (paragraph4.length - 5)


def participant (p : Person) : Bool :=
  if p = «elazar-ben-tzadok-unspecified» then decide ((paragraph2.drop 8).take 3 = ["אלעזר", "בר'", "צדוק"]) else
  false

theorem textualCase  :
    (participant «elazar-ben-tzadok-unspecified» = true) ∧
    (((words.drop 11).take 6 = ["שני", "מעשים", "העלה", "אבא", "מטבעין", "ליבנה"] ∧
     (words.drop 21).take 3 = ["כמין", "קליפות", "אדומות"] ∧
     (words.drop 57).take 3 = ["כמין", "שערות", "אדומות"]) ∧
    ((paragraph3.drop 4).take 3 = ["כמין","קליפות","אדומות"] ∧ (paragraph4.drop 5).take 3 = ["כמין","שערות","אדומות"])) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «elazar-ben-tzadok-unspecified» = true) ∧
    (((words.drop 47).take 5 = ["תטיל", "למים", "אם", "נמוחו", "טמאה"] ∧
     (words.drop 81).take 5 = ["תטיל", "למים", "אם", "נמוחו", "טמאה"]) ∧
    (shell134 = hair134 ∧ hair134 = ["תטיל","למים","אם","נמוחו","טמאה"])) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReportsFromTivinToYavne

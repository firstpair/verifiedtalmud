import VerifiedTalmud.Catalog
import VerifiedTalmud.ThePalmAndCedarInBavaBatra
/-! 25a:20. Start with Ḥiyya bar Lulyani’s name after his title. Compare the whole sequence through the two questions, including the Psalm reference in this edition. The sentence continues on Taanit 25b. Read the first three words of each conclusion beginning with לכך. Here the cedar answers the first objection. Bava Batra supplies the palm first. -/
namespace Talmud.ThePalmAndCedarAcrossThePage
open Catalog

def words : List String := ["דרש", "רבי", "חייא", "בר", "לולייני", "מאי", "דכתיב", "(תהלים", "צב,", "יג)", "צדיק", "כתמר", "יפרח", "כארז", "בלבנון", "ישגה", "אם", "נאמר", "תמר", "למה", "נאמר", "ארז", "ואם", "נאמר", "ארז", "למה", "נאמר", "תמר", "אילו", "נאמר", "תמר", "ולא", "נאמר", "ארז", "הייתי", "אומר", "מה", "תמר"]
def context25bp1 : List String := ["אין", "גזעו", "מחליף", "אף", "צדיק", "ח\"ו", "אין", "גזעו", "מחליף", "לכך", "נאמר", "ארז", "אילו", "נאמר", "ארז", "ולא", "נאמר", "תמר", "הייתי", "אומר", "מה", "ארז", "אין", "עושה", "פירות", "אף", "צדיק", "ח\"ו", "אין", "עושה", "פירות", "לכך", "נאמר", "תמר", "ונאמר", "ארז"]


def opening := (words.drop 2).take 26
def answers := [(context25bp1.drop 9).take 3,(context25bp1.drop 31).take 3]

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hiyya-b-julianus» then decide ((words.drop 1).take 4 = ["רבי", "חייא", "בר", "לולייני"]) else
  false

theorem sameQuestion :
    (inPassage «rebbi-hiyya-b-julianus» = true ∧
     (words.drop 1).take 6 = ["רבי", "חייא", "בר", "לולייני", "מאי", "דכתיב"] ∧
     (words.drop 16).take 12 = ["אם", "נאמר", "תמר", "למה", "נאמר", "ארז", "ואם", "נאמר", "ארז", "למה", "נאמר", "תמר"]) ∧
    (opening.length = 26 ∧ opening = ThePalmAndCedarInBavaBatra.opening ∧ (words.drop 28).take 3 ≠ ThePalmAndCedarInBavaBatra.paragraph15.take 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem reversedAnswers :
    (inPassage «rebbi-hiyya-b-julianus» = true ∧
     (context25bp1.drop 6).take 6 = ["אין", "גזעו", "מחליף", "לכך", "נאמר", "ארז"] ∧
     (context25bp1.drop 28).take 6 = ["אין", "עושה", "פירות", "לכך", "נאמר", "תמר"] ∧
     (words.drop 28).take 10 = ["אילו", "נאמר", "תמר", "ולא", "נאמר", "ארז", "הייתי", "אומר", "מה", "תמר"]) ∧
    (answers = ThePalmAndCedarInBavaBatra.answers.reverse ∧ answers ≠ ThePalmAndCedarInBavaBatra.answers ∧ answers.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThePalmAndCedarAcrossThePage

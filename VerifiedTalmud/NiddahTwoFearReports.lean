import VerifiedTalmud.Catalog
import VerifiedTalmud.FearAndAnOmittedExamination
/-! 39a:10. After the abbreviated attribution to Rabbi Meir, the fourteen words from “says” through the explanation about fear reproduce Niddah 9a exactly. The later passage states both sides of Rabbi Meir’s distinction. Reusing the earlier test, changing the fear condition distinguishes outcomes exactly when the expected time has arrived and examination was omitted. -/
namespace Talmud.NiddahTwoFearReports
open Catalog

def words : List String := ["הא", "מדסיפא", "ר\"מ", "רישא", "לאו", "ר\"מ", "כולה", "ר\"מ", "היא", "וה\"ק", "אם", "לא", "היתה", "במחבא", "והגיע", "שעת", "וסתה", "ולא", "בדקה", "טמאה", "שר\"מ", "אומר", "אם", "היתה", "במחבא", "והגיע", "שעת", "וסתה", "ולא", "בדקה", "טהורה", "שחרדה", "מסלקת", "את", "הדמים"]

def passageCore := (words.drop 21).take 14
def earlierCore := (FearAndAnOmittedExamination.words.drop 4).take 14

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 20).take 1 = ["שר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 22).take 13 = ["אם", "היתה", "במחבא", "והגיע", "שעת", "וסתה", "ולא", "בדקה", "טהורה", "שחרדה", "מסלקת", "את", "הדמים"]) ∧
    (passageCore = earlierCore ∧ passageCore.length = 14) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t u : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 10 = ["אם", "לא", "היתה", "במחבא", "והגיע", "שעת", "וסתה", "ולא", "בדקה", "טמאה"] ∧
     (words.drop 22).take 9 = ["אם", "היתה", "במחבא", "והגיע", "שעת", "וסתה", "ולא", "בדקה", "טהורה"]) ∧
    (passageCore = earlierCore ∧ (FearAndAnOmittedExamination.exceptionCase t u true ≠ FearAndAnOmittedExamination.exceptionCase t u false ↔ t = true ∧ u = true)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, (FearAndAnOmittedExamination.consequence t u).2⟩

end Talmud.NiddahTwoFearReports

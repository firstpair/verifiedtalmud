import VerifiedTalmud.Catalog
import VerifiedTalmud.FearAndAnOmittedExamination
/-! 16a:14. The quoted rule agrees with the earlier passage. At the due time with the examination omitted, the exception follows the presence of fear exactly. The comparison Abaye uses changes the result only if both the due time and omitted examination are present. The further conclusion about legal authority is a separate inference. -/
namespace Talmud.AbayeOnMeirsException
open Catalog

def words : List String := ["אמר", "אביי", "אף", "אנן", "נמי", "תנינא", "דתנן", "ר\"מ", "אומר", "אם", "היתה", "במחבא", "והגיע", "שעת", "וסתה", "ולא", "בדקה", "טהורה", "שחרדה", "מסלקת", "את", "הדמים", "טעמא", "דאיכא", "חרדה", "הא", "ליכא", "חרדה", "טמאה", "אלמא", "וסתות", "דאורייתא"]

def common := (words.drop 8).take 20

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabbi-meir» then decide ((words.drop 7).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 15 = ["ר\"מ", "אומר", "אם", "היתה", "במחבא", "והגיע", "שעת", "וסתה", "ולא", "בדקה", "טהורה", "שחרדה", "מסלקת", "את", "הדמים"]) ∧
    (common = (FearAndAnOmittedExamination.words.drop 4).take 20 ∧ FearAndAnOmittedExamination.exceptionCase true true f = f) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide,(FearAndAnOmittedExamination.textualCase f).2⟩

theorem consequence (t u : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 22).take 7 = ["טעמא", "דאיכא", "חרדה", "הא", "ליכא", "חרדה", "טמאה"]) ∧
    (common = (FearAndAnOmittedExamination.words.drop 4).take 20 ∧ (FearAndAnOmittedExamination.exceptionCase t u true ≠ FearAndAnOmittedExamination.exceptionCase t u false ↔ t = true ∧ u = true)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide,(FearAndAnOmittedExamination.consequence t u).2⟩

end Talmud.AbayeOnMeirsException

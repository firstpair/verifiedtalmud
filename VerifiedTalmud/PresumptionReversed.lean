import VerifiedTalmud.Catalog
/-! 17b:7–8. The first flag marks Rabban Shimon ben Gamliel rather than the Rabbis, the second the groom’s Shema rather than labor on the Ninth of Av. On the Ninth of Av he lets everyone act as a scholar. Each side’s position in one case is the opposite of its position in the other. -/
namespace Talmud.PresumptionReversed
open Catalog

def paragraph7 : List String := ["למימרא", "דרבן", "שמעון", "בן", "גמליאל", "חייש", "ליוהרא", "ורבנן", "לא", "חיישי", "ליוהרא", "והא", "איפכא", "שמעינן", "להו", "דתנן", "מקום", "שנהגו", "לעשות", "מלאכה", "בתשעה", "באב", "עושין", "מקום", "שנהגו", "שלא", "לעשות", "אין", "עושין", "וכל", "מקום", "תלמידי", "חכמים", "בטלים", "רבן", "שמעון", "בן", "גמליאל", "אומר", "לעולם", "יעשה", "כל", "אדם", "את", "עצמו", "כתלמיד", "חכם"]
def paragraph8 : List String := ["קשיא", "דרבנן", "אדרבנן", "קשיא", "דרבן", "שמעון", "בן", "גמליאל", "אדרבן", "שמעון", "בן", "גמליאל"]

def words : List String := paragraph7 ++ paragraph8
abbrev concerned (rsbg groomCase : Bool) := rsbg == groomCase

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 2).take 5 = ["שמעון", "בן", "גמליאל", "חייש", "ליוהרא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 39).take 8 = ["לעולם", "יעשה", "כל", "אדם", "את", "עצמו", "כתלמיד", "חכם"]) ∧
    (concerned true g = !concerned false g ∧ concerned true false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 47).take 3 = ["קשיא", "דרבנן", "אדרבנן"]) ∧
    (concerned p true = !concerned p false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PresumptionReversed

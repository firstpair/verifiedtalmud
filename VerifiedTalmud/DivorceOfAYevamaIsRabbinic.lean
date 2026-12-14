import VerifiedTalmud.Catalog
/-! 52b:6–7. The first flag marks a yevama he divorced, the second that the prohibition is from the Torah. A yevama’s divorce is rabbinic and the verse is only a support, so it does not forbid her by Torah law. -/
namespace Talmud.DivorceOfAYevamaIsRabbinic
open Catalog

def paragraph6 : List String := ["והתניא", "רבי", "עקיבא", "אומר", "מנין", "לנותן", "גט", "ליבמתו", "שנאסרה", "עליו", "עולמית", "שנאמר", "(דברים", "כד,", "ד)", "לא", "יוכל", "בעלה", "הראשון", "אשר", "שלחה", "אחר", "שילוח"]
def paragraph7 : List String := ["אמר", "רב", "אשי", "גט", "יבמין", "מדרבנן", "וקרא", "אסמכתא", "בעלמא"]

def words : List String := paragraph6 ++ paragraph7
abbrev forbiddenForever (divorcedYevama torahLevel : Bool) := divorcedYevama && torahLevel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 1).take 4 = ["רבי", "עקיבא", "אומר", "מנין"]) else
  if p = «rav-ashi» then decide ((words.drop 23).take 4 = ["אמר", "רב", "אשי", "גט"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 8).take 3 = ["שנאסרה", "עליו", "עולמית"]) ∧
    (forbiddenForever false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 26).take 3 = ["גט", "יבמין", "מדרבנן"]) ∧
    (forbiddenForever true false = false ∧ forbiddenForever true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DivorceOfAYevamaIsRabbinic

import VerifiedTalmud.Catalog
/-! 17a:7–8. The flags mark knowing one’s family and knowing one’s tribe. Rabbi Zeira explains the name as the mountain to which all turn; the baraita says anyone who does not know his family and tribe turns there. Rava adds that it is deeper than Sheol. The flags mark descent from the servants of Solomon and intermarriage with the next town. Harpanya is unfit through Meishon, Meishon through Tarmod, and Tarmod through the servants of Solomon. -/
namespace Talmud.HarpanyaAndTheServantsOfSolomon
open Catalog

def paragraph7 : List String := ["מאי", "הרפניא", "אמר", "ר'", "זירא", "הר", "שהכל", "פונין", "בו", "במתניתא", "תנא", "כל", "שאין", "מכיר", "משפחתו", "ושבטו", "נפנה", "לשם", "אמר", "רבא", "והיא", "עמוקה", "משאול", "שנאמר", "(הושע", "יג,", "יד)", "מיד", "שאול", "אפדם", "ממות", "אגאלם", "ואילו", "פסול", "דידהו", "לית", "להו", "תקנתא"]
def paragraph8 : List String := ["פסולי", "דהרפניא", "משום", "פסולי", "דמישון", "ופסולי", "דמישון", "משום", "פסולי", "דתרמוד", "פסולי", "דתרמוד", "משום", "עבדי", "שלמה"]

def words : List String := paragraph7 ++ paragraph8
abbrev turnsToHarpanya (knowsFamily knowsTribe : Bool) := !(knowsFamily && knowsTribe)
abbrev tainted (fromSolomonsServants intermarried : Bool) := fromSolomonsServants && intermarried

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 3).take 2 = ["ר'", "זירא"]) else
  if p = «rava» then decide ((words.drop 19).take 1 = ["רבא"]) else
  if p = «king-solomon» then decide ((words.drop 52).take 1 = ["שלמה"]) else
  false

theorem textualCase (f t : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rava» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 11).take 7 = ["כל", "שאין", "מכיר", "משפחתו", "ושבטו", "נפנה", "לשם"]) ∧
    (turnsToHarpanya true true = false ∧ turnsToHarpanya false t = true ∧ turnsToHarpanya f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases t <;> decide

theorem consequence (s m : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rava» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 48).take 5 = ["פסולי", "דתרמוד", "משום", "עבדי", "שלמה"]) ∧
    (tainted true true = true ∧ tainted false m = false ∧ tainted s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

end Talmud.HarpanyaAndTheServantsOfSolomon

import VerifiedTalmud.Catalog
/-! 11a:9–10. Rabbi Eliezer lists diverse kinds, a tereifa, one born by caesarean section, a tumtum and an androgynos; Shmuel explains that substitution is meant. Rabbi Eliezer of the baraita is taken to be Rabbi Eliezer ben Hyrcanus. The first flag marks that the animal was consecrated before the defect, the second the later defect. Rabbi Meir finds the case only where one consecrated the animal and it later became a tereifa, or consecrated a fetus later born by caesarean section. -/
namespace Talmud.NeitherConsecratedNorConsecrating
open Catalog

def paragraph9 : List String := ["תניא", "רבי", "אליעזר", "אומר", "כלאים", "וטרפה", "ויוצא", "דופן", "טומטום", "ואנדרוגינוס", "לא", "קדושין", "ולא", "מקדישין", "ואמר", "שמואל", "לא", "קדושין", "בתמורה", "ולא", "מקדישין", "[לעשות]", "תמורה"]
def paragraph10 : List String := ["ותניא", "א\"ר", "מאיר", "מאחר", "שאינן", "קדושין", "היאך", "מקדישין", "אי", "אתה", "מוצא", "אלא", "במקדיש", "בהמה", "ואחר", "כך", "נטרפה", "במקדיש", "ולד", "ויצא", "[דרך]", "דופן", "אלמא", "קדיש", "ולד"]

def words : List String := paragraph9 ++ paragraph10
abbrev excluded : List String := ["diverse kinds", "tereifa", "caesarean", "tumtum", "androgynos"]
abbrev canSubstitute (consecratedBefore defectAfter : Bool) : Bool := consecratedBefore && defectAfter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 4 = ["רבי", "אליעזר", "אומר", "כלאים"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 14).take 3 = ["ואמר", "שמואל", "לא"]) else
  if p = «rabbi-meir» then decide ((words.drop 25).take 3 = ["מאיר", "מאחר", "שאינן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 6 = ["כלאים", "וטרפה", "ויוצא", "דופן", "טומטום", "ואנדרוגינוס"]) ∧
    (excluded.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 31).take 9 = ["אי", "אתה", "מוצא", "אלא", "במקדיש", "בהמה", "ואחר", "כך", "נטרפה"]) ∧
    (canSubstitute true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.NeitherConsecratedNorConsecrating

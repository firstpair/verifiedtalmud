import VerifiedTalmud.Catalog
/-! 19b:5–7. A true flag means a view declares the sukka fit. Rav Yosef cites a teaching that reverses the Mishna’s attributions. A true flag marks a sukka that has a roof. -/
namespace Talmud.BridalCanopyInTheSukkah
open Catalog

def paragraph5 : List String := ["אביי", "אשכחיה", "לרב", "יוסף", "דקא", "גני", "בכילת", "חתנים", "בסוכה", "אמר", "ליה", "כמאן", "כר'", "אליעזר", "שבקת", "רבנן", "ועבדת", "כר'", "אליעזר"]
def paragraph6 : List String := ["אמר", "ליה", "ברייתא", "איפכא", "תני", "ר'", "אליעזר", "מכשיר", "וחכמים", "פוסלין", "שבקת", "מתניתין", "ועבדת", "כברייתא"]
def paragraph7 : List String := ["אמר", "ליה", "מתניתין", "יחידאה", "היא", "דתניא", "העושה", "סוכתו", "כמין", "צריף", "או", "שסמכה", "לכותל", "רבי", "נתן", "אומר", "רבי", "אליעזר", "פוסל", "מפני", "שאין", "לה", "גג", "וחכמים", "מכשירין:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev reversed (mishnaView : Bool) := !mishnaView
abbrev eliezerFit (hasRoof : Bool) := hasRoof

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 2 = ["לרב", "יוסף"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 46).take 2 = ["רבי", "נתן"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 49).take 3 = ["רבי", "אליעזר", "פוסל"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 25).take 4 = ["אליעזר", "מכשיר", "וחכמים", "פוסלין"]) ∧
    (reversed v = true ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 49).take 9 = ["רבי", "אליעזר", "פוסל", "מפני", "שאין", "לה", "גג", "וחכמים", "מכשירין:"]) ∧
    (eliezerFit r = false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BridalCanopyInTheSukkah

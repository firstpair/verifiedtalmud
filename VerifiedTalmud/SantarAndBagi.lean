import VerifiedTalmud.Catalog
/-! 68a:7–8. Items: 0 the outlying fields (bagi), 1 the field-overseer (bar maḥvanita). He says the santar is sold; on the view that the santar is the overseer, the fields are sold all the more. Shimon ben Avtulmos is left unnamed (no catalog entry). As the outlying fields (bagi), from “and sends water upon the fields” (Job 5:10). -/
namespace Talmud.SantarAndBagi
open Catalog

def paragraph7 : List String := ["רבן", "שמעון", "בן", "גמליאל", "אומר", "המוכר", "את", "העיר", "מכר", "את", "הסנטר:", "מאי", "סנטר", "הכא", "תרגימו", "בר", "מחווניתא", "שמעון", "בן", "אבטולמוס", "אומר", "באגי", "מאן", "דאמר", "בר", "מחווניתא", "כל", "שכן", "באגי", "מ\"ד", "באגי", "אבל", "בר", "מחווניתא", "לא", "מיזדבן"]
def paragraph8 : List String := ["תנן", "בית", "הבדים", "ובית", "השלחין", "סברוה", "מאי", "שלחין", "באגי", "דכתיב", "(איוב", "ה,", "י)", "ושולח", "מים", "על", "פני", "חוצות", "בשלמא", "למאן", "דאמר", "בר", "מחווניתא", "אמר", "תנא", "קמא", "באגי", "מיזדבני", "בר", "מחווניתא", "לא", "מיזדבן", "ואתא", "רבן", "שמעון", "בן", "גמליאל", "למימר", "אפילו", "בר", "מחווניתא", "נמי", "מיזדבן", "אלא", "למ\"ד", "באגי", "ת\"ק", "נמי", "הכי", "קאמר"]

def words : List String := paragraph7 ++ paragraph8
abbrev soldWithCity (item : Nat) (broadView : Bool) : Bool := item == 0 || (broadView && item == 1)
abbrev shelahinIsBagi (bagi : Nat) : Bool := bagi == 0

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 5).take 5 = ["המוכר", "את", "העיר", "מכר", "את"]) ∧
    (soldWithCity 0 false = true ∧ soldWithCity 1 true = true ∧ soldWithCity 1 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 49).take 5 = ["ושולח", "מים", "על", "פני", "חוצות"]) ∧
    (shelahinIsBagi 0 = true ∧ shelahinIsBagi 1 = false ∧ soldWithCity 0 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SantarAndBagi

import VerifiedTalmud.Catalog
/-! 34a:8–10. First makes second, well; but why should second make second? He is Rabbi Eliezer ben Hyrcanus, in debate with Rabbi Yehoshua. Degrees as numbers. Whatever disqualifies teruma makes liquids first-degree, so the liquid is first and makes the food second. -/
namespace Talmud.SecondDegreeThroughLiquids
open Catalog

def paragraph8 : List String := ["ור\"א", "טומאה", "משיעורין", "לא", "גמרינן", "ועוד", "לדבריך", "שאתה", "אומר", "על", "ראשון", "שני", "יפה", "אתה", "אומר", "שני", "שני", "למה"]
def paragraph9 : List String := ["אמר", "לו", "מצינו", "שהשני", "עושה", "שני", "ע\"י", "משקין"]
def paragraph10 : List String := ["אמר", "לו", "והא", "משקין", "נמי", "תחלה", "הוו", "דתנן", "כל", "הפוסל", "בתרומה", "מטמא", "משקין", "להיות", "תחלה", "חוץ", "מטבול", "יום"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev level (source : Nat) (viaLiquid : Bool) : Nat := if viaLiquid then 1 else source + 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 1 = ["ור\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 12 = ["לדבריך", "שאתה", "אומר", "על", "ראשון", "שני", "יפה", "אתה", "אומר", "שני", "שני", "למה"]) ∧
    (level 1 false = 2 ∧ level 2 false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 34).take 7 = ["כל", "הפוסל", "בתרומה", "מטמא", "משקין", "להיות", "תחלה"]) ∧
    (level 2 true = 1 ∧ level 1 false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondDegreeThroughLiquids

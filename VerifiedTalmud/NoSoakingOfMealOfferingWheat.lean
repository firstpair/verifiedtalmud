import VerifiedTalmud.Catalog
/-! 36a:14–15. The first flag marks kneading, the second soaking; kneading is done by diligent priests, soaking is not, so it is not soaked. רבי זירא is the catalog entry rav-zera. The flag marks the rule from the scooping onward and the number the step after it; from scooping on, the service is priestly, so the pouring and mixing before it are valid by anyone. -/
namespace Talmud.NoSoakingOfMealOfferingWheat
open Catalog

def paragraph14 : List String := ["אי", "הכי", "מילתת", "נמי", "לתית", "אלמה", "אמר", "רבי", "זירא", "אמר", "רבה", "בר", "ירמיה", "אמר", "שמואל", "חיטין", "של", "מנחות", "אין", "לותתין", "אותה", "לישה", "בזריזין", "איתא", "לתיתה", "ליתא", "בזריזין"]
def paragraph15 : List String := ["ולישה", "מי", "איתא", "בזריזין", "והכתיב", "(ויקרא", "ב,", "א)", "ויצק", "עליה", "שמן", "וגו'", "והביאה", "אל", "הכהן", "מקמיצה", "ואילך", "מצות", "כהונה", "לימד", "על", "יציקה", "ובלילה", "שכשירה", "בכל", "אדם"]

def words : List String := paragraph14 ++ paragraph15
abbrev diligentAct (kneading soaking : Bool) := kneading && !soaking
abbrev priestlyOnward (fromScooping : Bool) (step : Nat) : Bool := fromScooping && step ≥ 1

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 6).take 3 = ["אמר", "רבי", "זירא"]) else
  if p = «rabba-bar-yirmeya» then decide ((words.drop 10).take 3 = ["רבה", "בר", "ירמיה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabba-bar-yirmeya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 6 = ["חיטין", "של", "מנחות", "אין", "לותתין", "אותה"]) ∧
    (diligentAct true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabba-bar-yirmeya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 42).take 4 = ["מקמיצה", "ואילך", "מצות", "כהונה"]) ∧
    (priestlyOnward true 1 = true ∧ priestlyOnward false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoSoakingOfMealOfferingWheat

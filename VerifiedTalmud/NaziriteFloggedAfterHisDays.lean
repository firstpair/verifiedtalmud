import VerifiedTalmud.Catalog
/-! 14b:9–10. Rabbi Yosei son of Rabbi Ḥanina: for impurity, since “all the days” includes the days after completion, but not for shaving or wine. Shaving and wine are also written with “all the days”, so they too should include the days after completion; before completion every violation is flogged. -/
namespace Talmud.NaziriteFloggedAfterHisDays
open Catalog

def paragraph9 : List String := ["אמר", "ר'", "יוסי", "ברבי", "חנינא", "נזיר", "שכלו", "לו", "ימיו", "לוקה", "על", "הטומאה", "ואינו", "לוקה", "על", "התגלחת", "ולא", "על", "היין", "מאי", "שנא", "טומאה", "דלקי", "דאמר", "קרא", "(במדבר", "ו,", "ו)", "כל", "ימי", "הזירו", "לה'", "לרבות", "ימים", "שלאחר", "מלאת", "כימים", "שלפני", "מלאת"]
def paragraph10 : List String := ["אי", "הכי", "אתגלחת", "נמי", "ליחייב", "דהא", "אמר", "רחמנא", "(במדבר", "ו,", "ה)", "כל", "ימי", "נדר", "נזרו", "תער", "לא", "יעבור", "על", "ראשו", "לעשות", "ימים", "שלאחר", "מלאת", "כימים", "שלפני", "מלאת", "ותו", "(במדבר", "ו,", "ד)", "כל", "ימי", "נזרו", "מכל", "אשר", "יעשה", "מגפן", "היין", "לעשות", "ימים", "שלאחר", "מלאת", "כימים", "שלפני", "מלאת"]

def words : List String := paragraph9 ++ paragraph10
abbrev flogged (afterCompletion : Bool) (violation : String) : Bool := !afterCompletion || violation = "impurity"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 2).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 9).take 7 = ["לוקה", "על", "הטומאה", "ואינו", "לוקה", "על", "התגלחת"]) ∧
    (flogged true "impurity" = true ∧ flogged true "shaving" = false ∧ flogged true "wine" = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 54).take 5 = ["תער", "לא", "יעבור", "על", "ראשו"]) ∧
    (flogged false "shaving" = true ∧ flogged false "wine" = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NaziriteFloggedAfterHisDays

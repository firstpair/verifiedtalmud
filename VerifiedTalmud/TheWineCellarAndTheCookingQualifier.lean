import VerifiedTalmud.Catalog
/-! 95b:9–11. Restrict to a generic cellar of wine and one hundred barrels. Cooking indicates an explicit request for keeping quality. The alternative attributes the qualifier to the difficulty over this particular cellar. It declines to extend the inference to the generic sale. -/
namespace Talmud.TheWineCellarAndTheCookingQualifier
open Catalog

def paragraph9 : List String := ["ולמאן", "דדייק", "מדרב", "זביד", "קשיא", "ברייתא", "חסורי", "מחסרא", "והכי", "קתני", "במה", "דברים", "אמורים", "דאמר", "ליה", "למקפה", "הא", "לא", "אמר", "ליה", "למקפה", "מקבל", "ומרתף", "זה", "של", "יין", "ולא", "א\"ל", "למקפה", "נותן", "לו", "יין", "הנמכר", "בחנות"]
def paragraph10 : List String := ["ולמאן", "דדייק", "מברייתא", "קשיא", "דרב", "זביד", "דאוקימנא", "דא\"ל", "למקפה", "הא", "לא", "א\"ל", "למקפה", "מקבל"]
def paragraph11 : List String := ["הוא", "הדין", "דאע\"ג", "דלא", "א\"ל", "למקפה", "לא", "מקבל", "והאי", "דאוקימנא", "דא\"ל", "למקפה", "משום", "דקשיא", "זה", "אזה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev acceptTen (infer cooking : Bool) := infer && !cooking

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 2).take 2 = ["מדרב", "זביד"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-zevid» = true ∧
     (words.drop 0).take 4 = ["ולמאן", "דדייק", "מדרב", "זביד"] ∧
     (words.drop 10).take 12 = ["במה", "דברים", "אמורים", "דאמר", "ליה", "למקפה", "הא", "לא", "אמר", "ליה", "למקפה", "מקבל"]) ∧
    (acceptTen true c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-zevid» = true ∧
     (words.drop 34).take 6 = ["ולמאן", "דדייק", "מברייתא", "קשיא", "דרב", "זביד"] ∧
     (words.drop 48).take 8 = ["הוא", "הדין", "דאע\"ג", "דלא", "א\"ל", "למקפה", "לא", "מקבל"] ∧
     (words.drop 60).take 4 = ["משום", "דקשיא", "זה", "אזה"]) ∧
    (acceptTen true c ≠ acceptTen false c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheWineCellarAndTheCookingQualifier

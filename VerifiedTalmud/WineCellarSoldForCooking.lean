import VerifiedTalmud.Catalog
/-! 95b:4–5. The first flag says the buyer said he needs the wine for cooking, the second that a particular cellar was named. Where he said “for cooking”, as in Rav Zevid’s baraita, he must receive wine that is all good. When “this cellar” was sold for cooking, he receives good wine but accepts ten souring barrels per hundred; for “a wine cellar” for cooking he accepts none. -/
namespace Talmud.WineCellarSoldForCooking
open Catalog

def paragraph4 : List String := ["לא", "קשיא", "הא", "דאמר", "ליה", "למקפה", "הא", "דלא", "א\"ל", "למקפה", "דרב", "זביד", "דא\"ל", "למקפה", "ברייתא", "דלא", "א\"ל", "למקפה"]
def paragraph5 : List String := ["הלכך", "מרתף", "של", "יין", "וא\"ל", "למקפה", "נותן", "לו", "יין", "שכולו", "יפה", "מרתף", "זה", "של", "יין", "וא\"ל", "למקפה", "נותן", "לו", "יין", "שכולו", "יפה", "ומקבל", "עליו", "עשר", "קוססות", "למאה", "מרתף", "זה", "של", "יין", "ולא", "א\"ל", "למקפה", "נותן", "לו", "יין", "הנמכר", "בחנות"]

def words : List String := paragraph4 ++ paragraph5
abbrev allGood (forCooking specific : Bool) : Bool := forCooking || !specific
abbrev souringPerHundred (specific forCooking : Bool) : Nat := if specific && forCooking then 10 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 10).take 2 = ["דרב", "זביד"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-zevid» = true ∧
     (words.drop 0).take 6 = ["לא", "קשיא", "הא", "דאמר", "ליה", "למקפה"]) ∧
    (allGood true s = true ∧ allGood false true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-zevid» = true ∧
     (words.drop 40).take 5 = ["ומקבל", "עליו", "עשר", "קוססות", "למאה"]) ∧
    (souringPerHundred true true = 10 ∧ souringPerHundred false true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WineCellarSoldForCooking

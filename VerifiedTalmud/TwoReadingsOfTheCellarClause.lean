import VerifiedTalmud.Catalog
/-! 95b:8. For an unspecified wine cellar let one reading infer from Rav Zevid and the other insist on the first baraita. Keep the two views of Rav Aḥa and Ravina unassigned because the text gives no pairing. Use one hundred barrels and no cooking stipulation. The reading that applies “all good” directly protects the last ten as well. -/
namespace Talmud.TwoReadingsOfTheCellarClause
open Catalog

def words : List String := ["ומ\"ד", "לא", "מקבל", "דייק", "מברייתא", "דקתני", "מרתף", "של", "יין", "אני", "מוכר", "לך", "נותן", "לו", "יין", "שכולו", "יפה", "ואוקימנא", "דלא", "א\"ל", "למקפה"]
def context95bp6 : List String := ["איבעיא", "להו", "מרתף", "של", "יין", "ולא", "א\"ל", "למקפה", "מאי", "פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אמר", "מקבל", "וחד", "אמר", "לא", "מקבל"]
def context95bp7 : List String := ["מאן", "דאמר", "מקבל", "דייק", "מדרב", "זביד", "דקתני", "מרתף", "של", "יין", "אני", "מוכר", "לך", "נותן", "לו", "יין", "שכולו", "יפה", "ואוקימנא", "דאמר", "ליה", "למקפה", "טעמא", "דאמר", "ליה", "למקפה", "הא", "לא", "א\"ל", "למקפה", "מקבל"]
def context95bp5 : List String := ["הלכך", "מרתף", "של", "יין", "וא\"ל", "למקפה", "נותן", "לו", "יין", "שכולו", "יפה", "מרתף", "זה", "של", "יין", "וא\"ל", "למקפה", "נותן", "לו", "יין", "שכולו", "יפה", "ומקבל", "עליו", "עשר", "קוססות", "למאה", "מרתף", "זה", "של", "יין", "ולא", "א\"ל", "למקפה", "נותן", "לו", "יין", "הנמכר", "בחנות"]


def tolerance (inferFromZevid forCooking : Bool) : Nat :=
  if inferFromZevid && !forCooking then 10 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((context95bp6.drop 11).take 2 = ["רב", "אחא"]) else
  if p = «ravina-(i)» then decide ((context95bp6.drop 13).take 1 = ["ורבינא"]) else
  if p = «rav-zevid» then decide ((context95bp7.drop 4).take 2 = ["מדרב", "זביד"]) else
  false

theorem contrast (cooking : Bool) :
    (inPassage «rav-aha» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-zevid» = true ∧
     (context95bp5.drop 22).take 5 = ["ומקבל", "עליו", "עשר", "קוססות", "למאה"] ∧
     (words.drop 0).take 5 = ["ומ\"ד", "לא", "מקבל", "דייק", "מברייתא"] ∧
     (words.drop 17).take 4 = ["ואוקימנא", "דלא", "א\"ל", "למקפה"]) ∧
    ((tolerance true cooking ≠ tolerance false cooking ↔ cooking = false)) := by
  refine ⟨by decide, ?_⟩
  cases cooking <;> decide

theorem soundWine :
    (inPassage «rav-aha» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 6).take 11 = ["מרתף", "של", "יין", "אני", "מוכר", "לך", "נותן", "לו", "יין", "שכולו", "יפה"]) ∧
    (100 - tolerance false false = 100 ∧ 100 - tolerance true false = 90) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReadingsOfTheCellarClause

import VerifiedTalmud.Catalog
/-! 67a:5–7. Assume the seller relies on the agent’s reference to kinship as Rabba bar Rav Huna explains. The first coordinate represents return of the field. The second coordinate records judicial recovery in this case. The competing classifications remain alternatives. -/
namespace Talmud.TheRelativesAndTheReturnOfTheField
open Catalog

def paragraph5 : List String := ["ההיא", "איתתא", "דאמרה", "ליה", "לההוא", "גברא", "זיל", "זבין", "לי", "ארעא", "מקריביי", "אזל", "זבן", "לה", "א\"ל", "אי", "הוו", "לי", "זוזי", "מהדרת", "לה", "ניהלי", "א\"ל", "את", "ונוולא", "אחי"]
def paragraph6 : List String := ["אמר", "רבה", "בר", "רב", "הונא", "כל", "את", "ונוולא", "אחי", "אמר", "סמכא", "דעתיה", "ולא", "גמר", "ומקני"]
def paragraph7 : List String := ["ארעא", "הדרה", "פירי", "מאי", "רבית", "קצוצה", "הוו", "ויוצאין", "בדיינין", "או", "דילמא", "כי", "אבק", "רבית", "הוו", "ואין", "יוצאין"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev authority := «rabbah-b-rav-huna»
abbrev restoration (relies fixedInterest : Bool) := (relies, relies && fixedInterest)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 27).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 15).take 7 = ["אי", "הוו", "לי", "זוזי", "מהדרת", "לה", "ניהלי"] ∧
     (words.drop 26).take 5 = ["אמר", "רבה", "בר", "רב", "הונא"] ∧
     (words.drop 36).take 5 = ["סמכא", "דעתיה", "ולא", "גמר", "ומקני"]) ∧
    (authority = «rabbah-b-rav-huna» ∧ (restoration true f).1 = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 41).take 4 = ["ארעא", "הדרה", "פירי", "מאי"] ∧
     (words.drop 45).take 5 = ["רבית", "קצוצה", "הוו", "ויוצאין", "בדיינין"] ∧
     (words.drop 53).take 5 = ["אבק", "רבית", "הוו", "ואין", "יוצאין"]) ∧
    (restoration true f = (true,true) ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheRelativesAndTheReturnOfTheField

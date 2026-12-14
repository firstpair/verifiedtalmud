import VerifiedTalmud.Catalog
/-! 120a:14–15. Hash is eaten by itself and so would take impurity of food alone; the mishna’s kifa does not. Spices are not eaten alone but join the meat; the second flag marks joining. -/
namespace Talmud.KifaSpicesNotHash
open Catalog

def paragraph14 : List String := ["והקיפה:", "מאי", "קיפה", "אמר", "רבה", "פירמא"]
def paragraph15 : List String := ["א\"ל", "אביי", "הוא", "עצמו", "יטמא", "טומאת", "אוכלין", "אלא", "אמר", "רב", "פפא", "תבלין"]

def words : List String := paragraph14 ++ paragraph15
abbrev fitsMishna (eatenAlone joinsMeat : Bool) := joinsMeat && !eatenAlone

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 3).take 2 = ["אמר", "רבה"]) else
  if p = «abaye» then decide ((words.drop 6).take 2 = ["א\"ל", "אביי"]) else
  if p = «rav-pappa» then decide ((words.drop 14).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 1).take 5 = ["מאי", "קיפה", "אמר", "רבה", "פירמא"]) ∧
    (fitsMishna true j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (j : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 13).take 5 = ["אלא", "אמר", "רב", "פפא", "תבלין"]) ∧
    (fitsMishna false j = j) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.KifaSpicesNotHash

import VerifiedTalmud.Catalog
/-! 80a:4–5. If the maidservant had one of the listed defects, slipped in among the others, the buyer was misled. The flags mark that all listed defects were present and that one real defect was hidden among them. Rav Aḥa son of Rava asked Rav Ashi; Rav Mordekhai reported in Rava’s name that the sale stands. -/
namespace Talmud.AllTheDefectsListedNoMistakenSale
open Catalog

def paragraph4 : List String := ["תניא", "נמי", "הכי", "המוכר", "שפחה", "לחבירו", "ואמר", "לו", "שפחה", "זו", "שוטה", "היא", "ניכפית", "היא", "משועממת", "היא", "והיה", "בה", "מום", "אחד", "וסנפו", "בין", "המומין", "הרי", "זה", "מקח", "טעות", "מום", "זה", "ומום", "אחר", "אין", "זה", "מקח", "טעות"]
def paragraph5 : List String := ["א\"ל", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "היו", "בה", "כל", "המומין", "הללו", "מהו", "אמר", "ליה", "רב", "מרדכי", "לרב", "אשי", "הכי", "אמרינן", "משמיה", "דרבא", "היו", "בה", "כל", "המומין", "הללו", "אין", "זה", "מקח", "טעות"]

def words : List String := paragraph4 ++ paragraph5
abbrev mistakenSale (allPresent oneHidden : Bool) := oneHidden && !allPresent

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 36).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 41).take 1 = ["אשי"]) else
  if p = «rav-mordekhai» then decide ((words.drop 50).take 2 = ["רב", "מרדכי"]) else
  if p = «rava» then decide ((words.drop 39).take 1 = ["דרבא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-mordekhai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 7 = ["וסנפו", "בין", "המומין", "הרי", "זה", "מקח", "טעות"]) ∧
    (mistakenSale false h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-mordekhai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 58).take 9 = ["היו", "בה", "כל", "המומין", "הללו", "אין", "זה", "מקח", "טעות"]) ∧
    (mistakenSale true h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.AllTheDefectsListedNoMistakenSale

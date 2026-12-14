import VerifiedTalmud.Catalog
/-! 43b:3–4. A true flag marks a woman who had been fully married. Assume months of thirty days. -/
namespace Talmud.BetrothingAWidowInMourning
open Catalog

def paragraph3 : List String := ["אי", "הכי", "היינו", "ר'", "יהודה", "איכא", "בינייהו", "נשואה", "ליארס", "רבי", "יהודה", "סבר", "נשואה", "מותרת", "ליארס", "ורבי", "יוסי", "סבר", "נשואה", "אסורה", "ליארס"]
def paragraph4 : List String := ["וסבר", "ר'", "יוסי", "נשואה", "אסורה", "ליארס", "והתניא", "רבי", "יוסי", "אומר", "כל", "הנשים", "יתארסו", "חוץ", "מן", "האלמנה", "מפני", "האיבול", "וכמה", "איבול", "שלה", "שלשים", "יום", "וכולן", "לא", "ינשאו", "עד", "שיהו", "להן", "ג'", "חדשים"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayBetrothYehuda (wasMarried : Bool) := true
abbrev mayBetrothYose (wasMarried : Bool) := !wasMarried

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 3 = ["רבי", "יהודה", "סבר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 15).take 3 = ["ורבי", "יוסי", "סבר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 9).take 12 = ["רבי", "יהודה", "סבר", "נשואה", "מותרת", "ליארס", "ורבי", "יוסי", "סבר", "נשואה", "אסורה", "ליארס"]) ∧
    (mayBetrothYehuda m = mayBetrothYose m ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (mourning wait : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 39).take 5 = ["וכמה", "איבול", "שלה", "שלשים", "יום"]) ∧
    (mourning = 30 → wait = 3 * 30 → wait = 3 * mourning) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BetrothingAWidowInMourning

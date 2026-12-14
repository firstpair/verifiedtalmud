import VerifiedTalmud.Catalog
/-! 22a:15–16. So that each would not build his own altar and burn his own red heifer; the concern for enmity makes the unlearned trusted. The flags mark an unlearned person and that concern. According to Rabbi Yosei, who is concerned for enmity; with that concern everyone is trusted. -/
namespace Talmud.EnmityOfTheUnlearned
open Catalog

def paragraph15 : List String := ["ומאן", "תנא", "דחייש", "לאיבה", "רבי", "יוסי", "היא", "דתניא", "א\"ר", "יוסי", "מפני", "מה", "הכל", "נאמנין", "על", "טהרת", "יין", "ושמן", "כל", "ימות", "השנה", "כדי", "שלא", "יהא", "כל", "אחד", "ואחד", "הולך", "ובונה", "במה", "לעצמו", "ושורף", "פרה", "אדומה", "לעצמו"]
def paragraph16 : List String := ["אמר", "רב", "פפא", "כמאן", "מקבלינן", "האידנא", "סהדותא", "מע\"ה", "כמאן", "כרבי", "יוסי"]

def words : List String := paragraph15 ++ paragraph16
abbrev trusted (unlearned concernedForEnmity : Bool) : Bool := !unlearned || concernedForEnmity

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 4).take 2 = ["רבי", "יוסי"]) else
  if p = «rav-pappa» then decide ((words.drop 36).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 21).take 10 = ["כדי", "שלא", "יהא", "כל", "אחד", "ואחד", "הולך", "ובונה", "במה", "לעצמו"]) ∧
    (trusted true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 38).take 4 = ["כמאן", "מקבלינן", "האידנא", "סהדותא"]) ∧
    (trusted a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.EnmityOfTheUnlearned

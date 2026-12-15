import VerifiedTalmud.Catalog
/-! 54a:14–17. First flag: relations with a male; second: the male is a close paternal relative. Each case incurs two transgressions. First flag: the prohibition is known only from an a fortiori inference; second: one holds that punishment may be derived from such an inference. This is the dispute of Abaye and Rava, and the two readings of Rabbi Yehuda follow its two sides. -/
namespace Talmud.TwoTransgressionsWithOnesFather
open Catalog

def paragraph14 : List String := ["תניא", "נמי", "הכי", "הבא", "על", "אביו", "חייב", "שתים", "הבא", "על", "אחי", "אביו", "חייב", "שתים"]
def paragraph15 : List String := ["איכא", "דאמרי", "דלא", "כרבי", "יהודה"]
def paragraph16 : List String := ["ואיכא", "דאמרי", "אפילו", "תימא", "רבי", "יהודה", "ומייתי", "לה", "בק\"ו", "מאחי", "אביו", "ומה", "אחי", "אביו", "דקורבה", "דאביו", "הוא", "חייב", "שתים", "אביו", "לא", "כ\"ש"]
def paragraph17 : List String := ["וקמיפלגי", "בפלוגתא", "דאביי", "ורבא", "מר", "סבר", "עונשין", "מן", "הדין", "ומר", "סבר", "אין", "עונשין", "מן", "הדין"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev transgressions (male paternalKin : Bool) : Nat := (if male then 1 else 0) + (if paternalKin then 1 else 0)
abbrev punishable (derivedByInference punishesFromInference : Bool) : Bool := !derivedByInference || punishesFromInference

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 2 = ["רבי", "יהודה"]) else
  if p = «abaye» then decide ((words.drop 43).take 1 = ["דאביי"]) else
  if p = «rava» then decide ((words.drop 44).take 1 = ["ורבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 5 = ["הבא", "על", "אביו", "חייב", "שתים"]) ∧
    (transgressions true true = 2 ∧ transgressions true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 45).take 11 = ["מר", "סבר", "עונשין", "מן", "הדין", "ומר", "סבר", "אין", "עונשין", "מן", "הדין"]) ∧
    (punishable true p = p ∧ punishable false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TwoTransgressionsWithOnesFather

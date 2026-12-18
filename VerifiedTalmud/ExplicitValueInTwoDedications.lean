import VerifiedTalmud.Catalog
/-! 38b:12–13. Rabbah reports Rav at 38b:8 on an unspecified dedication. The proposed reading takes the baraita to dedicate monetary value explicitly. Assume both reports concern dedication. The question asks why the earlier report cannot receive the same reading. -/
namespace Talmud.ExplicitValueInTwoDedications
open Catalog

def paragraph12 : List String := ["ת\"ש", "(ויקרא", "כז,", "כח)", "אך", "כל", "חרם", "וגו'", "מאדם", "אלו", "עבדיו", "ושפחותיו", "הכנענים", "הכא", "במאי", "עסקינן", "דאמר", "לדמי"]
def paragraph13 : List String := ["אי", "הכי", "אידך", "נמי", "דאמר", "לדמי"]

def words : List String := paragraph12 ++ paragraph13
def context38bp8 : List String := ["אמר", "רבה", "אמר", "רב", "המקדיש", "עבדו", "יצא", "לחירות", "מאי", "טעמא", "גופיה", "לא", "קדיש", "לדמי", "לא", "קאמר", "דליהוי", "(דברים", "יד,", "ב)", "עם", "קדוש", "קאמר"]
abbrev challenge2053 (dedication explicitValue : Bool) := dedication && !explicitValue
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context38bp8.drop 1).take 1 = ["רבה"]) else
  if p = «rav» then decide ((context38bp8.drop 3).take 1 = ["רב"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 5 = ["מאדם", "אלו", "עבדיו", "ושפחותיו", "הכנענים"] ∧
     (words.drop 16).take 2 = ["דאמר", "לדמי"]) ∧
    (challenge2053 d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav» = true ∧
     (words.drop 18).take 6 = ["אי", "הכי", "אידך", "נמי", "דאמר", "לדמי"]) ∧
    (challenge2053 true a = true ∧ challenge2053 true b = false ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ExplicitValueInTwoDedications

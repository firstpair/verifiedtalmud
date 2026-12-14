import VerifiedTalmud.Catalog
/-! 39b:9–10. Amounts are in perutot, taking a silver ma’a as 32 perutot, so two ma’a are 64. Rav measures the claim, Shmuel the denied part. On Shmuel’s reading of the verse the denied part itself must be two silver ma’a. -/
namespace Talmud.TwoSilverOfClaimOrOfDenial
open Catalog

def paragraph9 : List String := ["אמר", "רבא", "דיקא", "מתניתין", "כותיה", "דרב", "וקראי", "כותיה", "דשמואל", "דיקא", "מתני'", "כותיה", "דרב", "דקתני", "הטענה", "שתי", "כסף", "וההודאה", "שוה", "פרוטה", "ואילו", "כפירת", "טענה", "פרוטה", "לא", "קתני", "ותנן", "נמי", "ההודאה", "בפרוטה", "ואילו", "כפירה", "בפרוטה", "לא", "קתני"]
def paragraph10 : List String := ["וקראי", "כותיה", "דשמואל", "דכתיב", "(שמות", "כב,", "ו)", "כי", "יתן", "איש", "אל", "רעהו", "כסף", "או", "כלים", "לשמור", "מה", "כלים", "שנים", "אף", "כסף", "שנים", "מה", "כסף", "דבר", "חשוב", "אף", "כל", "דבר", "חשוב", "וקאמר", "רחמנא", "(שמות", "כב,", "ח)", "כי", "הוא", "זה"]

def words : List String := paragraph9 ++ paragraph10
def oathDue (followRav : Bool) (claim admitted : Nat) : Bool := decide (1 ≤ admitted) && (if followRav then decide (64 ≤ claim) else decide (64 ≤ claim - admitted))

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "דיקא"]) else
  if p = «rav» then decide ((words.drop 4).take 2 = ["כותיה", "דרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 2 = ["כותיה", "דשמואל"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 6 = ["הטענה", "שתי", "כסף", "וההודאה", "שוה", "פרוטה"]) ∧
    (oathDue true 64 1 = true ∧ oathDue false 64 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 51).take 6 = ["מה", "כלים", "שנים", "אף", "כסף", "שנים"]) ∧
    (oathDue false 65 1 = true ∧ oathDue false 64 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoSilverOfClaimOrOfDenial

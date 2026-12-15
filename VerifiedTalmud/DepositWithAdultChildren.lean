import VerifiedTalmud.Catalog
/-! 36a:15–17. Read the listed failures as separate cases. Compare children of different ages with no blanket objection to delegation. Test the universal objection on adult children. The text only begins Rava’s response here. -/
namespace Talmud.DepositWithAdultChildren
open Catalog

def paragraph15 : List String := ["מתיב", "רמי", "בר", "חמא", "המפקיד", "מעות", "אצל", "חבירו", "צררן", "והפשילן", "לאחוריו", "מסרן", "לבנו", "ובתו", "הקטנים", "ונעל", "בפניהם", "שלא", "כראוי", "חייב", "שלא", "שמר", "כדרך", "השומרים"]
def paragraph16 : List String := ["טעמא", "דקטנים", "הא", "גדולים", "פטור", "אמאי", "נימא", "ליה", "אין", "רצוני", "שיהא", "פקדוני", "ביד", "אחר"]
def paragraph17 : List String := ["אמר", "רבא", "כל", "המפקיד"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev liable (minor otherFault blanketObjection : Bool) := minor || otherFault || blanketObjection

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 1).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rava» then decide ((words.drop 39).take 1 = ["רבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 8 = ["מתיב", "רמי", "בר", "חמא", "המפקיד", "מעות", "אצל", "חבירו"] ∧
     (words.drop 11).take 4 = ["מסרן", "לבנו", "ובתו", "הקטנים"] ∧
     (words.drop 24).take 5 = ["טעמא", "דקטנים", "הא", "גדולים", "פטור"]) ∧
    (liable true f false ≠ liable false f false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (b : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 29).take 9 = ["אמאי", "נימא", "ליה", "אין", "רצוני", "שיהא", "פקדוני", "ביד", "אחר"] ∧
     (words.drop 38).take 4 = ["אמר", "רבא", "כל", "המפקיד"]) ∧
    (liable false false b = false ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DepositWithAdultChildren

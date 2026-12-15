import VerifiedTalmud.Catalog
/-! 112a:7–8. Fix nonpayment by the intermediary. Coordinates record the employer’s violation and the worker’s ability to return. True selects Rabbah. Compare the two readings of the same phrase. -/
namespace Talmud.RecourseAfterAWageReferral
open Catalog

def paragraph7 : List String := ["המחהו", "אצל", "חנוני", "ואצל", "שולחני", "אינו", "עובר:", "איבעיא", "להו", "חוזר", "או", "אינו", "חוזר", "רב", "ששת", "אמר", "אינו", "חוזר", "ורבה", "אמר", "חוזר"]
def paragraph8 : List String := ["אמר", "רבה", "מנא", "אמינא", "לה", "מדקתני", "אינו", "עובר", "עליו", "מעבר", "הוא", "דלא", "עבר", "הא", "מיהדר", "הדר", "ורב", "ששת", "אמר", "מאי", "אינו", "עובר", "אינו", "בתורת", "לעבור:"]

def words : List String := paragraph7 ++ paragraph8
abbrev referral (rabbah : Bool) := (false,rabbah)

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 13).take 2 = ["רב", "ששת"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 18).take 1 = ["ורבה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 7 = ["המחהו", "אצל", "חנוני", "ואצל", "שולחני", "אינו", "עובר:"] ∧
     (words.drop 13).take 8 = ["רב", "ששת", "אמר", "אינו", "חוזר", "ורבה", "אמר", "חוזר"]) ∧
    (referral r = (false,true) ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 30).take 7 = ["מעבר", "הוא", "דלא", "עבר", "הא", "מיהדר", "הדר"] ∧
     (words.drop 37).take 9 = ["ורב", "ששת", "אמר", "מאי", "אינו", "עובר", "אינו", "בתורת", "לעבור:"]) ∧
    ((referral true).1 = (referral false).1 ∧ (referral true).2 ≠ (referral false).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RecourseAfterAWageReferral

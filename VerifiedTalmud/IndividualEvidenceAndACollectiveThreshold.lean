import VerifiedTalmud.Catalog
/-! 111b:6. Hold the local and tribal qualifications fixed. Compare a group of exactly half with one additional resident in a positive even population. Use a two-person counterexample. Even four witness attestations in aggregate and warnings for both need not give two attestations for each person. -/
namespace Talmud.IndividualEvidenceAndACollectiveThreshold
open Catalog

def words : List String := ["מתני׳", "אנשי", "עיר", "הנדחת", "אין", "להם", "חלק", "לעוה\"ב", "שנאמר", "(דברים", "יג,", "יד)", "יצאו", "אנשים", "בני", "בליעל", "מקרבך", "וידיחו", "את", "(אנשי)", "[יושבי]", "עירם", "ואינן", "נהרגים", "עד", "שיהיו", "מדיחיה", "מאותה", "העיר", "ומאותו", "השבט", "ועד", "שיודח", "רובה", "ועד", "שידיחוה", "אנשים", "הדיחוה", "נשים", "וקטנים", "או", "שהודח", "מיעוטה", "או", "שהיה", "מדיחיה", "חוצה", "לה", "הרי", "אלו", "כיחידים", "וצריכין", "ב'", "עדים", "והתראה", "לכל", "אחד", "ואחד"]

abbrev majority1237 (n total : Nat) := total < 2*n
abbrev supported1237 {α : Type} (count : α → Nat) (warned : α → Prop) := ∀ x, 2 ≤ count x ∧ warned x

theorem textualCase (k : Nat) :
    ((words.drop 31).take 3 = ["ועד", "שיודח", "רובה"]) ∧
    (0 < k → ¬ majority1237 k (2*k) ∧ majority1237 (k+1) (2*k)) := by
  refine ⟨by decide, ?_⟩
  unfold majority1237
  omega

theorem consequence  :
    ((words.drop 51).take 7 = ["וצריכין", "ב'", "עדים", "והתראה", "לכל", "אחד", "ואחד"]) ∧
    (∃ c : Bool → Nat, c true + c false = 4 ∧ ¬ supported1237 c (fun _ => True)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨fun b => if b then 4 else 0, by decide, ?_⟩
  intro h
  have bad : 2 ≤ 0 := (h false).1
  omega

end Talmud.IndividualEvidenceAndACollectiveThreshold

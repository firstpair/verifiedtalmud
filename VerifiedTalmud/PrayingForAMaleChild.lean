import VerifiedTalmud.Catalog
/-! 60a:11. The flag says whether the wife is already pregnant. A vain prayer. -/
namespace Talmud.PrayingForAMaleChild
open Catalog

def words : List String := ["היתה", "אשתו", "מעוברת", "ואמר", "יהי", "רצון", "שתלד", "כו'", "הרי", "זו", "תפלת", "שוא:"]

abbrev vain2457 (alreadyPregnant : Bool) : Bool := alreadyPregnant

theorem textualCase  :
    ((words.drop 0).take 7 = ["היתה", "אשתו", "מעוברת", "ואמר", "יהי", "רצון", "שתלד"]) ∧
    (vain2457 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 4 = ["הרי", "זו", "תפלת", "שוא:"]) ∧
    (vain2457 true = true ∧ vain2457 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrayingForAMaleChild

import VerifiedTalmud.Catalog
/-! 42a:20. Rav Ḥisda’s test predicts no specific construction blessing where a gentile may construct the object. The blessing for reaching the season is separate. Gentile writing is invalid for phylacteries. The opposite eligibility values force opposite predictions under this test, refuting its generality. -/
namespace Talmud.TwoTestsOfTheConstructionBlessing
open Catalog

def words : List String := ["סוכה", "מסייע", "ליה", "תפילין", "הוי", "תיובתיה"]

abbrev agrees716 (gentileValid blessing : Bool) := (!gentileValid) == blessing

theorem textualCase  :
    ((words.drop 0).take 3 = ["סוכה", "מסייע", "ליה"]) ∧
    (agrees716 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    ((words.drop 3).take 3 = ["תפילין", "הוי", "תיובתיה"]) ∧
    (agrees716 g false ≠ agrees716 (!g) false ∧ agrees716 false false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TwoTestsOfTheConstructionBlessing

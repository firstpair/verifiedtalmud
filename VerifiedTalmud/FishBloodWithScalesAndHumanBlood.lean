import VerifiedTalmud.Catalog
/-! 21b:17–18. The flags mark blood gathered in a vessel and fish scales in it. With scales it is permitted; without them Rav forbids it, since it looks like other blood. The flags mark animal blood and the blood of bipeds. Human blood is forbidden but carries no liability, against Rav Sheshet who said it does not even require abstention. -/
namespace Talmud.FishBloodWithScalesAndHumanBlood
open Catalog

def paragraph17 : List String := ["אלא", "כי", "תניא", "ההיא", "מתניתא", "דאית", "ביה", "קשקשים", "כי", "קאמר", "רב", "אסור", "דלית", "ביה", "קשקשים"]
def paragraph18 : List String := ["אמר", "רב", "ששת", "דם", "מהלכי", "שתים", "אפילו", "מצות", "פרוש", "אין", "בו", "מיתיבי", "דם", "הטחול", "דם", "הלב", "דם", "הכליות", "דם", "אברים", "הרי", "אלו", "בלא", "תעשה", "דם", "מהלכי", "שתים", "דם", "שרצים", "ורמשים", "אסור", "ואין", "חייב", "עליו", "כי", "תניא", "אסור"]

def words : List String := paragraph17 ++ paragraph18
abbrev fishBloodPermitted (inVessel scales : Bool) := !inVessel || scales
abbrev karet (animalBlood bipedBlood : Bool) := animalBlood && !bipedBlood

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 10).take 1 = ["רב"]) else
  if p = «rav-sheshet» then decide ((words.drop 16).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 5).take 3 = ["דאית", "ביה", "קשקשים"]) ∧
    (fishBloodPermitted true true = true ∧ fishBloodPermitted true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 45).take 4 = ["אסור", "ואין", "חייב", "עליו"]) ∧
    (karet true false = true ∧ karet a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FishBloodWithScalesAndHumanBlood

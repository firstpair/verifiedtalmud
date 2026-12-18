import VerifiedTalmud.Catalog
/-! 13b:17–19. Compare blood collection and placing the handful. For an indispensable transfer into a vessel both proposed tests agree whether the transfer is active or passive. For an essential act such as dipping the finger, the response requires a counterpart in the model offering. Here the relevant counterpart is placement in a vessel. -/
namespace Talmud.TwoTestsForAnEquivalentRite
open Catalog

def paragraph17 : List String := ["אילימא", "דדמי", "לקבלה", "מי", "דמי", "התם", "ממילא", "הכא", "איהו", "קא", "שקיל", "ורמי"]
def paragraph18 : List String := ["אלא", "כיון", "דלא", "סגי", "דלא", "יהיב", "על", "כרחיה", "עבודה", "חשובה", "היא", "ה\"נ", "כיון", "דלא", "סגי", "דלא", "עביד", "לה", "על", "כרחי'", "היינו", "הולכה"]
def paragraph19 : List String := ["לא", "לעולם", "דדמי", "לקבלה", "ודקאמרת", "הכא", "ממילא", "התם", "איהו", "קא", "שקיל", "ויהיב", "כיון", "דאידי", "ואידי", "מתן", "כלי", "הוא", "מה", "לי", "ממילא", "מה", "לי", "קא", "שקיל", "ויהיב"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev byNeed1337 (essential : Bool) := essential
abbrev byVessel1337 (vessel : Bool) (_active : Bool) := vessel

theorem textualCase (active : Bool) :
    ((words.drop 5).take 7 = ["התם", "ממילא", "הכא", "איהו", "קא", "שקיל", "ורמי"] ∧
     (words.drop 13).take 10 = ["כיון", "דלא", "סגי", "דלא", "יהיב", "על", "כרחיה", "עבודה", "חשובה", "היא"]) ∧
    (byNeed1337 true = byVessel1337 true active) := by
  refine ⟨by decide, ?_⟩
  cases active <;> decide

theorem consequence (vessel : Bool) :
    ((words.drop 46).take 6 = ["כיון", "דאידי", "ואידי", "מתן", "כלי", "הוא"] ∧
     (words.drop 52).take 8 = ["מה", "לי", "ממילא", "מה", "לי", "קא", "שקיל", "ויהיב"]) ∧
    (byNeed1337 true ≠ byVessel1337 vessel true ↔ vessel = false) := by
  refine ⟨by decide, ?_⟩
  cases vessel <;> decide

end Talmud.TwoTestsForAnEquivalentRite

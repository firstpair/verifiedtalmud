import VerifiedTalmud.Catalog
/-! 30b:13–14. The first flag says the doubtful betrothal is treated as forbidding the rival; the second that the same man later betroths the sister with a certain betrothal. Seeing the rival treated as bound, they would take the first betrothal as valid and the second as void. -/
namespace Talmud.StringencyLeadingToLeniency
open Catalog

def paragraph13 : List String := ["האי", "חומרא", "דאתי", "לידי", "קולא", "הוא", "זימנין", "דאזיל", "הוא", "ומקדש", "לה", "לאחותה", "קדושי", "ודאי"]
def paragraph14 : List String := ["ואי", "נמי", "זימנין", "דאתא", "אחר", "ומקדש", "לה", "לדידה", "קדושי", "ודאי", "וכיון", "דאסר", "לה", "מר", "לצרה", "לייבומי", "אמרי", "דקמא", "קדושין", "ודבתרא", "לאו", "קדושין"]

def words : List String := paragraph13 ++ paragraph14
abbrev leniencyRisk (rivalForbidden certainLater : Bool) := rivalForbidden && certainLater

theorem textualCase (c : Bool) :
    ((words.drop 6).take 8 = ["זימנין", "דאזיל", "הוא", "ומקדש", "לה", "לאחותה", "קדושי", "ודאי"]) ∧
    (leniencyRisk true c = c ∧ leniencyRisk false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r c : Bool) :
    ((words.drop 30).take 6 = ["אמרי", "דקמא", "קדושין", "ודבתרא", "לאו", "קדושין"]) ∧
    (leniencyRisk r c = true → r = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

end Talmud.StringencyLeadingToLeniency

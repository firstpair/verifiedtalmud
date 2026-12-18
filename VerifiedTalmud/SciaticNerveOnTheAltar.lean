import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 90b:2–3. Only what is permitted to Israel may be offered. The first flag marks what Israel may eat, the second Rabbi’s view. Like fat and blood, forbidden to eat yet offered, so the attached nerve may go up with the flesh. -/
namespace Talmud.SciaticNerveOnTheAltar
open Catalog

def paragraph2 : List String := ["ורבנן", "(יחזקאל", "מה,", "טו)", "ממשקה", "ישראל", "מן", "המותר", "לישראל"]
def paragraph3 : List String := ["ורבי", "מידי", "דהוה", "אחלב", "ודם", "ורבנן", "מצותן", "בכך", "שאני"]

def words : List String := paragraph2 ++ paragraph3
abbrev onAltar (permittedToIsrael rabbi : Bool) : Bool := permittedToIsrael || rabbi


def participant (p : Person) : Bool :=
  if p = «ezekiel» then decide ((paragraph2.drop 1).take 1 = ["(יחזקאל"]) else
  if p = «rabi» then decide ((paragraph3.drop 0).take 1 = ["ורבי"]) else
  false

theorem textualCase (r : Bool) :
    (participant «ezekiel» = true ∧
     participant «rabi» = true) ∧
    (((words.drop 4).take 5 = ["ממשקה", "ישראל", "מן", "המותר", "לישראל"]) ∧
    (onAltar false false = false ∧ onAltar true r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (participant «ezekiel» = true ∧
     participant «rabi» = true) ∧
    (((words.drop 10).take 4 = ["מידי", "דהוה", "אחלב", "ודם"]) ∧
    (onAltar false true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SciaticNerveOnTheAltar

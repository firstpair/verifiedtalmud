import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 18a:10. The first flag marks the Rabbis’ view, the second that the animal is the offspring of a peace offering. The dissenting Tanna is written ר"א; the English reads Rabbi Eliezer, but the abbreviation is not resolved here. The Rabbis say the offspring is sacrificed as a peace offering; any animal that is not such an offspring is offered on both views. -/
namespace Talmud.OffspringOfPeaceOffering
open Catalog

def words : List String := ["מתני׳", "ר\"א", "אומר", "ולד", "שלמים", "לא", "יקרב", "שלמים", "וחכ\"א", "יקרב"]

abbrev offered (followsRabbis offspringOfPeace : Bool) := !offspringOfPeace || followsRabbis


def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 1 = ["ר\"א"]) else
  false

theorem textualCase (r : Bool) :
    (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (((words.drop 3).take 5 = ["ולד", "שלמים", "לא", "יקרב", "שלמים"]) ∧
    (offered r true = r)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r o : Bool) :
    (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (((words.drop 6).take 1 = ["יקרב"]) ∧
    (offered true o = true ∧ offered r false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> cases o <;> decide

end Talmud.OffspringOfPeaceOffering

import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 114b:7. In the proposed analogy, keeping the two grains together in a jar lacks the connection to soil. Restricting the model to these two grains, a change of rooting status matters precisely when both grains are present. -/
namespace Talmud.GrainJarObjection
open Catalog

def words : List String := ["אלא", "אמר", "רב", "אידי", "בר", "אבין", "משום", "דאיכא", "למימר", "כלאי", "זרעים", "יוכיחו", "שאסור", "פרי", "עם", "פרי", "ומותר", "פרי", "עם", "האם", "כלום", "נאסר", "פרי", "עם", "פרי", "אלא", "ע\"י", "האם", "דהא", "חיטי", "ושערי", "בכדא", "ולא", "מיתסרו"]

abbrev seedMixture (wheat barley rooted : Bool) := wheat && barley && rooted


def participant (p : Person) : Bool :=
  if p = «rav-idi-bar-avin-unspecified» then decide ((words.drop 2).take 4 = ["רב", "אידי", "בר", "אבין"]) else
  false

theorem textualCase (w b : Bool) :
    (participant «rav-idi-bar-avin-unspecified» = true) ∧
    (((words.drop 28).take 6 = ["דהא", "חיטי", "ושערי", "בכדא", "ולא", "מיתסרו"]) ∧
    (seedMixture w b false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> cases b <;> decide

theorem consequence (w b : Bool) :
    (participant «rav-idi-bar-avin-unspecified» = true) ∧
    (((words.drop 20).take 8 = ["כלום", "נאסר", "פרי", "עם", "פרי", "אלא", "ע\"י", "האם"]) ∧
    (seedMixture w b true ≠ seedMixture w b false ↔ w = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> cases b <;> decide

end Talmud.GrainJarObjection

import VerifiedTalmud.Catalog
/-! 121a:19. Rabbi Yose’s question presupposes that designation as food is required and preliminary wetting is unnecessary for this case. The reason continues beyond this paragraph. Compare only these two prerequisites for susceptibility. A designated dry specimen separates the rules. -/
namespace Talmud.DesignationWithoutPriorWetting
open Catalog

def words : List String := ["ותניא", "א\"ר", "יוסי", "מפני", "מה", "אמרו", "נבלת", "עוף", "טהור", "צריכה", "מחשבה", "ואינה", "צריכה", "הכשר", "מפני"]

abbrev ready110 (requiresWetting designated wet : Bool) := designated && (!requiresWetting || wet)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 1 = ["יוסי"]) else
  false

theorem textualCase (d w : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 1).take 2 = ["א\"ר", "יוסי"] ∧
     (words.drop 6).take 8 = ["נבלת", "עוף", "טהור", "צריכה", "מחשבה", "ואינה", "צריכה", "הכשר"]) ∧
    (ready110 false d w = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases w <;> decide

theorem consequence (d w : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 9).take 5 = ["צריכה", "מחשבה", "ואינה", "צריכה", "הכשר"]) ∧
    (ready110 false d w ≠ ready110 true d w ↔ d = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases w <;> decide

end Talmud.DesignationWithoutPriorWetting

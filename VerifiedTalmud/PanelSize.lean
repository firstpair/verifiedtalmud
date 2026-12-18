import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 25b:8–9. ARGUMENT The three-member teaching is the premise of the objection to a lone adjudicator. -/
namespace Talmud.PanelSize
open Catalog

def panel (via source : Person) (others : Nat) :=
  via = «rav-hiyya-b-avin» ∧ source = «rav-amram» ∧ 1 + others = 3

def attribution8 : List String := ["גמ'", "הא", "התירה", "ישאנה", "במאי", "עסקינן", "אילימא", "בחד", "חד", "מי", "מצי", "מתיר", "והאמר", "(רב", "אמר)", "ר'", "חייא", "בר", "אבין", "אמר", "רב", "עמרם", "תנא", "התרת", "נדרים", "בשלשה"]

def participant (p : Person) : Bool :=
  if p = «rav» then decide ((attribution8.drop 13).take 2 = ["(רב", "אמר)"]) else
  false

theorem colleagues (n : Nat) : (participant «rav» = true) ∧
    (panel «rav-hiyya-b-avin» «rav-amram» n ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  simp [panel]; omega

theorem solo : (participant «rav» = true) ∧
    (¬panel «rav-hiyya-b-avin» «rav-amram» 0 ∧ ¬panel «rav-hiyya-b-avin» «rav-amram» 1) := by
  refine ⟨by decide, ?_⟩
  unfold panel; decide

end Talmud.PanelSize

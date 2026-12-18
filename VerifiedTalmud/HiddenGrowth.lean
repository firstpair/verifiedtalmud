import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HiddenGrowth
open Catalog
set_option autoImplicit false

def suspicion (p : Person) (l d m : Prop) := p=«rava» ∧ ((l → d ∨ m))

def attribution1 : List String := ["טבי", "רישבא", "אמר", "שמואל", "אף", "גידולי", "תרומה", "תרומה", "בו", "ביום", "גזרו", "מ\"ט", "א\"ר", "חנינא", "גזירה", "משום", "תרומה", "טהורה", "ביד", "ישראל"]

def participant (p : Person) : Bool :=
  if p = «tavi-rishba-shabbat-17b» then decide ((attribution1.drop 0).take 2 = ["טבי", "רישבא"]) else
  if p = «shmuel-(amora)» then decide ((attribution1.drop 2).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution1.drop 12).take 2 = ["א\"ר", "חנינא"]) else
  false

theorem objection (l d m : Prop) (x : suspicion «rava» l d m) (a : ¬d ∧ ¬m) : (participant «tavi-rishba-shabbat-17b» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    (¬l ∧ ¬suspicion «rava» True d m) := by
  refine ⟨by decide, ?_⟩
  unfold suspicion at *
  grind

theorem limits (d m : Prop) : (participant «tavi-rishba-shabbat-17b» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    ((suspicion «rava» True d m ∧ suspicion «rava» False d m) ↔ d ∨ m) := by
  refine ⟨by decide, ?_⟩
  unfold suspicion at *
  grind

end Talmud.HiddenGrowth

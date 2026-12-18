import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WinepressDilution
open Catalog
set_option autoImplicit false

def counts (p q : Person) (h c m a b : Nat) := p=«rabbi-meir» ∧ q=«rabbi-eliezer-b-tzadok-unspecified» ∧ (m=0 ∧ a=h ∧ b=h+c)

def attribution3 : List String := ["דתנן", "שותין", "על", "הגת", "בין", "בחמין", "ובין", "בצונן", "ופטור", "דברי", "רבי", "מאיר", "רבי", "אליעזר", "בר", "צדוק", "מחייב"]

def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-tzadok-unspecified» then decide ((attribution3.drop 12).take 4 = ["רבי", "אליעזר", "בר", "צדוק"]) else
  false

theorem agreement (h c m a b : Nat) (x : counts «rabbi-meir» «rabbi-eliezer-b-tzadok-unspecified» h c m a b) : (participant «rabbi-eliezer-b-tzadok-unspecified» = true) ∧
    ((a=m ↔ h=0) ∧ (a=b ↔ c=0)) := by
  refine ⟨by decide, ?_⟩
  unfold counts at *
  grind

theorem mixed (h c m a b : Nat) (x : counts «rabbi-meir» «rabbi-eliezer-b-tzadok-unspecified» h c m a b) : (participant «rabbi-eliezer-b-tzadok-unspecified» = true) ∧
    ((m<a ∧ a<b ↔ h>0 ∧ c>0) ∧ (a-m=b-a ↔ h=c)) := by
  refine ⟨by decide, ?_⟩
  unfold counts at *
  grind

end Talmud.WinepressDilution

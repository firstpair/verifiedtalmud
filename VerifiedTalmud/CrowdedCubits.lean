import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CrowdedCubits
open Catalog
set_option autoImplicit false

def density (p : Person) (a n : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (n=4*a)

def attribution15 : List String := ["וא\"ר", "יוחנן", "כשהיינו", "לומדין", "תורה", "אצל", "ר'", "אושעיא", "היינו", "יושבין", "ארבעה", "ארבעה", "באמה", "אמר", "רבי", "כשהיינו", "לומדין", "תורה", "אצל", "רבי", "אלעזר", "בן", "שמוע", "היינו", "יושבין", "ששה", "ששה", "באמה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((attribution15.drop 6).take 2 = ["ר'", "אושעיא"]) else
  if p = «rabi» then decide ((attribution15.drop 13).take 3 = ["אמר", "רבי", "כשהיינו"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((attribution15.drop 19).take 4 = ["רבי", "אלעזר", "בן", "שמוע"]) else
  false

theorem difference (a n b : Nat) (x : density «rabbi-yochanan-b-napacha» a n) (y : b=6*a) : (participant «rabbi-oshaya» = true ∧
     participant «rabi» = true ∧
     participant «rabbi-elazar-b-shamua» = true) ∧
    (b=n+2*a ∧ 2*b=3*n) := by
  refine ⟨by decide, ?_⟩
  unfold density at *
  grind

theorem sameGroup (a b n : Nat) (x : density «rabbi-yochanan-b-napacha» a n) (y : n=6*b) : (participant «rabbi-oshaya» = true ∧
     participant «rabi» = true ∧
     participant «rabbi-elazar-b-shamua» = true) ∧
    (2*a=3*b ∧ n % 12=0) := by
  refine ⟨by decide, ?_⟩
  unfold density at *
  grind

end Talmud.CrowdedCubits

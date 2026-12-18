import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CityMajority
open Catalog
set_option autoImplicit false

def passes (p : Person) (refugees others elders : Nat) :=
  p = «rabbi-elazar-b-pedat» ∧ 2*refugees ≤ refugees+others ∧ 0 < elders

def attribution16 : List String := ["א\"ר", "אלעזר", "עיר", "שרובה", "רוצחים", "אינה", "קולטת", "שנאמר", "(יהושע", "כ,", "ד)", "ודבר", "באזני", "זקני", "העיר", "ההיא", "את", "דבריו", "ולא", "שהושוו", "דבריהן", "לדבריו"]
def attribution17 : List String := ["וא\"ר", "אלעזר", "עיר", "שאין", "בה", "זקנים", "אינה", "קולטת", "דבעינן", "זקני", "העיר", "וליכא", "איתמר", "עיר", "שאין", "בה", "זקנים", "רבי", "אמי", "ור'", "אסי", "חד", "אומר", "קולטת", "וחד", "אומר", "אינה", "קולטת", "למאן", "דאמר", "אינה", "קולטת", "בעינן", "זקני", "העיר", "וליכא", "למאן", "דאמר", "קולטת", "מצוה", "בעלמא"]

def participant (p : Person) : Bool :=
  if p = «joshua» then decide ((attribution16.drop 8).take 1 = ["(יהושע"]) else
  if p = «rabbi-ammi» then decide ((attribution17.drop 17).take 2 = ["רבי", "אמי"]) else
  if p = «rabbi-assi» then decide ((attribution17.drop 19).take 2 = ["ור'", "אסי"]) else
  false

theorem threshold (r n e k : Nat) :
    (participant «joshua» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-assi» = true) ∧
    (passes «rabbi-elazar-b-pedat» (r+k) n e ↔
      passes «rabbi-elazar-b-pedat» r n e ∧ k ≤ n-r) := by
  refine ⟨by decide, ?_⟩
  simp [passes]
  omega

theorem tie (r e : Nat) :
    (participant «joshua» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-assi» = true) ∧
    (passes «rabbi-elazar-b-pedat» r r e ∧
    ¬passes «rabbi-elazar-b-pedat» (r+1) r e ↔ 0 < e) := by
  refine ⟨by decide, ?_⟩
  simp [passes]
  omega

end Talmud.CityMajority

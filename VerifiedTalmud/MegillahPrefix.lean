import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MegillahPrefix
open Catalog
set_option autoImplicit false

def scroll (p : Person) (n w r : Nat) := p=«rav» ∧ (0<n ∧ w=n ∧ 0<r ∧ r≤w)

def attribution19 : List String := ["א\"ר", "חלבו", "אמר", "רב", "חמא", "בר", "גוריא", "אמר", "רב", "הלכה", "כדברי", "האומר", "כולה", "ואפי'", "למאן", "דאמר", "מאיש", "יהודי", "צריכה", "שתהא", "כתובה", "כולה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-helbo» then decide ((attribution19.drop 1).take 1 = ["חלבו"]) else
  if p = «rav-hama-b-gurya» then decide ((attribution19.drop 3).take 4 = ["רב", "חמא", "בר", "גוריא"]) else
  false

theorem suffix (n w r : Nat) (x : scroll «rav» n w r) (h : r<n) : (participant «rabbi-helbo» = true ∧
     participant «rav-hama-b-gurya» = true) ∧
    (0<w-r ∧ ¬scroll «rav» n r r) := by
  refine ⟨by decide, ?_⟩
  unfold scroll at *
  grind

theorem extend (n w r k : Nat) (x : scroll «rav» n w r) : (participant «rabbi-helbo» = true ∧
     participant «rav-hama-b-gurya» = true) ∧
    ((scroll «rav» n w (r+k) ↔ k≤n-r) ∧ scroll «rav» n w n) := by
  refine ⟨by decide, ?_⟩
  unfold scroll at *
  grind

end Talmud.MegillahPrefix

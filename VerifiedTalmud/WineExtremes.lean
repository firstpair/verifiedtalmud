import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WineExtremes
open Catalog
set_option autoImplicit false

def rating (p : Person) (r w t : Nat) := p=«rav-chisda» ∧ (r<t ∧ t<w ∧ 1≤r ∧ w≤60)

def attribution12 : List String := ["אמר", "מר", "עוקבא", "האי", "מאן", "דשתי", "טיליא", "חיורא", "אחזתו", "ויתק", "אמר", "רב", "חסדא", "שיתין", "מיני", "חמרא", "הוו", "מעליא", "דכולהו", "סומקא", "ריחתנא", "גריעא", "דכולהו", "טיליא", "חיורא"]

def participant (p : Person) : Bool :=
  if p = «mar-ukva» then decide ((attribution12.drop 1).take 2 = ["מר", "עוקבא"]) else
  false

theorem capacity (r w t : Nat) (h : rating «rav-chisda» r w t) : (participant «mar-ukva» = true) ∧
    ((t-r-1)+(w-t-1)≤57) := by
  refine ⟨by decide, ?_⟩
  unfold rating at *
  grind

theorem imbalance (r w t : Nat) (h : rating «rav-chisda» r w t) (k : r=1) (l : w=60) : (participant «mar-ukva» = true) ∧
    (t-r≠w-t ∧ (30≤t-r ∨ 30≤w-t)) := by
  refine ⟨by decide, ?_⟩
  unfold rating at *
  grind

end Talmud.WineExtremes

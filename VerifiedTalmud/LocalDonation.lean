import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LocalDonation
open Catalog
set_option autoImplicit false

/- Model smallness by an inclusive local ceiling for a fixed donation.
   Values are comparison units, not historical appraisals. -/
def objection (p : Person) (amount ordinary localBound : Nat) :=
  p = «rabbah-tosafaah» ∧ ordinary < amount ∧ amount ≤ localBound

def attribution21 : List String := ["רבינא", "איקלע", "לבי", "מחוזא", "אתו", "נשי", "דבי", "מחוזא", "רמו", "קמיה", "כבלי", "ושירי", "קביל", "מינייהו", "א\"ל", "רבה", "תוספאה", "לרבינא", "והתניא", "גבאי", "צדקה", "מקבלין", "מהן", "דבר", "מועט", "אבל", "לא", "דבר", "מרובה", "א\"ל", "הני", "לבני", "מחוזא", "דבר", "מועט", "נינהו:"]

def participant (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((attribution21.drop 0).take 1 = ["רבינא"]) else
  false

theorem possible (a b : Nat) :
    (participant «ravina-(i)» = true) ∧
    ((∃ n, objection «rabbah-tosafaah» n a b) ↔ a < b) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨n,_,l,h⟩
    omega
  · intro h
    exact ⟨a+1,rfl,by omega,by omega⟩

theorem minimal_change (n a k : Nat) (h : a < n) :
    (participant «ravina-(i)» = true) ∧
    (objection «rabbah-tosafaah» n a (a+k) ↔ n-a ≤ k) := by
  refine ⟨by decide, ?_⟩
  simp [objection,h]
  omega

theorem no_universal (n a b : Nat) (h : objection «rabbah-tosafaah» n a b) :
    (participant «ravina-(i)» = true) ∧
    (¬∃ small : Nat → Prop, (small n ↔ n ≤ a) ∧ (small n ↔ n ≤ b)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,hf,hg⟩
  exact Nat.not_le.mpr h.2.1 (hf.mp (hg.mpr h.2.2))

end Talmud.LocalDonation

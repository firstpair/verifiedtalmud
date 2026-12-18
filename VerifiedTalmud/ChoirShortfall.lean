import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ChoirShortfall
open Catalog
set_option autoImplicit false

def choir (a m k : Nat) := (a<k ∧ k≤a+m)

def attribution15 : List String := ["רבי", "אליעזר", "בן", "יעקב", "אומר", "אין", "עולין", "מן", "המנין", "כו':", "תנא", "וסועדי", "הלוים", "היו", "נקראין", "ותנא", "דידן", "כיון", "דהני", "קטין", "קלייהו", "והני", "עב", "קלייהו", "הני", "מקטטי", "והני", "לא", "מקטטי", "קרי", "להו", "צערי:"]

def participant (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-choir» then decide ((attribution15.drop 0).take 4 = ["רבי", "אליעזר", "בן", "יעקב"]) else
  false

theorem shortfall (a m k : Nat) (h : choir a m k) : (participant «eliezer-ben-yaakov-choir» = true) ∧
    (0<k-a ∧ k-a≤m ∧ a<a+m) := by
  refine ⟨by decide, ?_⟩
  unfold choir at *
  grind

theorem replacement (a m k r : Nat) (h : choir a m k) (x : r≤m) : (participant «eliezer-ben-yaakov-choir» = true) ∧
    ((a+r≥k ↔ r≥k-a) ∧ a+r+(m-r)=a+m) := by
  refine ⟨by decide, ?_⟩
  unfold choir at *
  grind

end Talmud.ChoirShortfall

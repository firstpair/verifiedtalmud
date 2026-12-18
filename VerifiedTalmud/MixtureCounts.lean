import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 100a:16-20. Eliezer and Yehoshua select four or one for the mixed requirement. They contest whether addition and omission apply in a mixture.
MODEL: Compare numerical excess and shortfall only. No inference that either prohibition actually applies to a mixture.
-/
namespace Talmud.MixtureCounts
open Catalog

def prescribed (v : Person) :=
  if v=«rabbi-eliezer-b-hyrcanus» then 4 else 1

def attribution16 : List String := ["אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "כתנאי", "הניתנין", "במתנה", "אחת", "שנתערבו", "בניתנין", "מתנה", "אחת", "ינתנו", "במתנה", "אחת", "מתן", "ד'", "במתן", "ד'", "ינתנו", "במתן", "ד'"]

def participant (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((attribution16.drop 1).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem tradeoff (n : Nat) (h : prescribed «rabbi-yehoshua-b-hananyah»≤n) (k : n≤prescribed «rabbi-eliezer-b-hyrcanus») :
    (participant «rav-huna-b-r-yehoshua» = true) ∧
    (n-prescribed «rabbi-yehoshua-b-hananyah»+(prescribed «rabbi-eliezer-b-hyrcanus»-n)=3) := by
  refine ⟨by decide, ?_⟩
  simp [prescribed,«rabbi-yehoshua-b-hananyah»,«rabbi-eliezer-b-hyrcanus»] at *; omega

theorem middle (n : Nat) :
    (participant «rav-huna-b-r-yehoshua» = true) ∧
    (n-prescribed «rabbi-yehoshua-b-hananyah» ≠ prescribed «rabbi-eliezer-b-hyrcanus»-n) := by
  refine ⟨by decide, ?_⟩
  simp [prescribed,«rabbi-yehoshua-b-hananyah»,«rabbi-eliezer-b-hyrcanus»]; omega

end Talmud.MixtureCounts

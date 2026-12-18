import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TreeOpening
open Catalog
set_option autoImplicit false

def opening (p : Person) (w : Nat) := p=«rabbi-yohanan-b-nuri» ∧ (w≤10)

def attribution5 : List String := ["ומנא", "תימרא", "דשני", "לן", "בין", "עשר", "ליותר", "מעשר", "דאמר", "ליה", "רבי", "יוחנן", "לריש", "לקיש", "לא", "כך", "היה", "המעשה", "שהלך", "רבי", "יהושע", "אצל", "ר'", "יוחנן", "בן", "נורי", "ללמוד", "תורה", "אף", "על", "פי", "שבקי", "בהלכות", "כלאים", "ומצאו", "שיושב", "בין", "האילנות", "ומתח", "זמורה", "מאילן", "לאילן", "ואמר", "לו", "רבי", "אי", "גפנים", "כאן", "מהו", "לזרוע", "כאן", "אמר", "לו", "בעשר", "מותר", "ביותר", "מעשר", "אסור"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution5.drop 10).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution5.drop 12).take 2 = ["לריש", "לקיש"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((attribution5.drop 19).take 2 = ["רבי", "יהושע"]) else
  false

theorem crossing (w k : Nat) (h : opening «rabbi-yohanan-b-nuri» w) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true) ∧
    (¬ opening «rabbi-yohanan-b-nuri» (w+k) ↔ 10-w<k) := by
  refine ⟨by decide, ?_⟩
  unfold opening at *
  grind

theorem symmetric (w k : Nat) (h : opening «rabbi-yohanan-b-nuri» (w+2*k)) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true) ∧
    (opening «rabbi-yohanan-b-nuri» (w+k) ∧ k≤5) := by
  refine ⟨by decide, ?_⟩
  unfold opening at *
  grind

end Talmud.TreeOpening

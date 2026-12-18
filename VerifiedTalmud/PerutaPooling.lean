import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 23b:9-11. Rabbi Yoḥanan permits combining the values of the three grains to reach a peruta.
MODEL: Use integral subdivisions and consider the value threshold alone, leaving the general oath count unassigned.
-/
namespace Talmud.PerutaPooling
open Catalog

def test (v : Person) (unit wheat barley spelt : Nat) := v=«rabbi-yochanan-b-napacha» ∧ unit≤wheat+barley+spelt

def attribution11 : List String := ["פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אמר", "אפרטי", "מיחייב", "אכללי", "לא", "מיחייב", "וחד", "אמר", "אכללי", "נמי", "מיחייב"]

def participant (p : Person) : Bool :=
  if p = «rav-aha» then decide ((attribution11.drop 0).take 4 = ["פליגי", "בה", "רב", "אחא"]) else
  if p = «ravina-(i)» then decide ((attribution11.drop 4).take 2 = ["ורבינא", "חד"]) else
  false

theorem residual (u a b c : Nat) :
    (participant «rav-aha» = true ∧
     participant «ravina-(i)» = true) ∧
    (test «rabbi-yochanan-b-napacha» u a b c ↔ u-(a+b)≤c) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem essential (u a b c : Nat) (h : test «rabbi-yochanan-b-napacha» u a b c) (k : ¬test «rabbi-yochanan-b-napacha» u a b 0) :
    (participant «rav-aha» = true ∧
     participant «ravina-(i)» = true) ∧
    (0<c ∧ a+b<u) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.PerutaPooling

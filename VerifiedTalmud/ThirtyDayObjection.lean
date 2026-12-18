import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ThirtyDayObjection
open Catalog

/- SOURCE: Yevamot 111b:19–21.
MODELING: Compare Meir’s thirty-day rule in the cited baraita with Yose’s seclusion test. Count completed days with zero denoting immediate objection and thirty denoting expiration. -/

def thirtyDayObjection (p : Person) (days : Nat) (secluded : Prop) :=
 (p=«rabbi-meir» ∧ (days<30)) ∨ (p=«rabbi-yose-b-chalafta» ∧ (¬secluded ∨ days=0))

def attribution20 : List String := ["אמר", "רבי", "יוחנן", "רבי", "מאיר", "היא", "דתניא", "טענת", "בתולים", "כל", "שלשים", "יום", "דברי", "רבי", "מאיר"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution20.drop 1).take 2 = ["רבי", "יוחנן"]) else
  false

theorem contrast (days : Nat) (secluded : Prop) : (participant «rabbi-yochanan-b-napacha» = true) ∧
    (thirtyDayObjection «rabbi-meir» days secluded ∧ ¬thirtyDayObjection «rabbi-yose-b-chalafta» days secluded ↔ secluded ∧ 0<days ∧ days<30) := by
  refine ⟨by decide, ?_⟩
  have ne : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold thirtyDayObjection; grind

theorem intersection (days : Nat) (secluded : Prop) : (participant «rabbi-yochanan-b-napacha» = true) ∧
    (thirtyDayObjection «rabbi-yose-b-chalafta» days secluded ∧ ¬thirtyDayObjection «rabbi-meir» days secluded ↔ ¬secluded ∧ 30≤days) := by
  refine ⟨by decide, ?_⟩
  have ne : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold thirtyDayObjection; grind

end Talmud.ThirtyDayObjection

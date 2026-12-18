import VerifiedTalmud.Catalog
/-! Dimi reports Yohanan’s restriction on exchanging objects at 87a:18. If the two domains are governed by Torah law, either reading of the proposed extension predicts the restriction. The proposed answer distinguishes rabbinic domains. The objection in 87b:2 challenges its application to Yohanan. Test the proposed distinction without settling that objection. -/
namespace Talmud.TheProposedDistinctionBetweenDomains
open Catalog

def earlier : List String := ["התם", "רשויות", "דאורייתא"]
def later : List String := ["הכא", "רשויות", "דרבנן"]

def context87ap18 : List String := ["והא","כי","אתא","רב","דימי","אמר","רבי","יוחנן","מקום","שאין","בו","ארבעה","על","ארבעה","מותר","לבני","רשות","היחיד","ולבני","רשות","הרבים","לכתף","עליו","ובלבד","שלא","יחליפו"]
abbrev report1903 (a b : Person) := a = «rav-dimi» ∧ b = «rabbi-yochanan-b-napacha» ∧
  (context87ap18.drop 3).take 5 = ["רב","דימי","אמר","רבי","יוחנן"]
abbrev bar1903 (torah extend : Bool) := torah || extend

theorem textualCase (e : Bool) :
    (report1903 «rav-dimi» «rabbi-yochanan-b-napacha» ∧ context87ap18.drop 23 = ["ובלבד","שלא","יחליפו"] ∧ earlier = ["התם","רשויות","דאורייתא"]) ∧
    (bar1903 true e = true ∧ bar1903 true e = bar1903 true (!e)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (t : Bool) :
    (report1903 «rav-dimi» «rabbi-yochanan-b-napacha» ∧ earlier.drop 1 = ["רשויות","דאורייתא"] ∧ later = ["הכא","רשויות","דרבנן"]) ∧
    (bar1903 t false ≠ bar1903 t true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheProposedDistinctionBetweenDomains

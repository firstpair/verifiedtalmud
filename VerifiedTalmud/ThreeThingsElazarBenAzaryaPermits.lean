import VerifiedTalmud.Catalog
/-! 23a:8. Items are numbered from zero. He permits three things that the Rabbis forbid; under the Rabbis none is permitted, and there is no fourth. The flag says the view is Rabbi Elazar ben Azarya’s. His cow went out on Shabbat with a strap between its horns, which he counts as an ornament and the Rabbis as a burden. -/
namespace Talmud.ThreeThingsElazarBenAzaryaPermits
open Catalog

def words : List String := ["מתני׳", "שלשה", "דברים", "רבי", "אלעזר", "בן", "עזריה", "מתיר", "וחכמים", "אוסרים", "פרתו", "יוצאה", "ברצועה", "שבין", "קרניה"]

abbrev permits (byElazar : Bool) (item : Nat) : Bool := byElazar && decide (item < 3)
abbrev strapIsBurden (byElazar : Bool) : Bool := !byElazar

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 3).take 5 = ["רבי", "אלעזר", "בן", "עזריה", "מתיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 1).take 9 = ["שלשה", "דברים", "רבי", "אלעזר", "בן", "עזריה", "מתיר", "וחכמים", "אוסרים"]) ∧
    (permits true 0 = true ∧ permits true 2 = true ∧ permits true 3 = false ∧ permits false 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 10).take 5 = ["פרתו", "יוצאה", "ברצועה", "שבין", "קרניה"]) ∧
    (strapIsBurden e = !e ∧ permits e 0 = !(strapIsBurden e)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ThreeThingsElazarBenAzaryaPermits

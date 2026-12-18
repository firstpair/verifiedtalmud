import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MatAperture
open Catalog
set_option autoImplicit false

def mat (u e m : Nat) := (0<e ∧ m=7*u+e ∧ u>0)

def attribution19 : List String := ["אלא", "רב", "המנונא", "הכי", "קא", "מיבעיא", "ליה", "כגון", "דאייתי", "מחצלת", "דהוי", "ז'", "ומשהו", "וחקק", "בה", "ג'", "ושבק", "בה", "ד'", "ומשהו", "ואוקמיה", "בפחות", "מג'"]

def participant (p : Person) : Bool :=
  if p = «rav-hamnuna-unspecified-bavli» then decide ((attribution19.drop 1).take 2 = ["רב", "המנונא"]) else
  false

theorem solid (u e m : Nat) (h : mat u e m) : (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    (m-3*u=4*u+e ∧ m-3*u>4*u) := by
  refine ⟨by decide, ?_⟩
  unfold mat at *
  grind

theorem suspension (u e m g : Nat) (h : mat u e m) (x : g<3*u) : (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    ((10*u≤m+g ↔ 3*u-g≤e)) := by
  refine ⟨by decide, ?_⟩
  unfold mat at *
  grind

end Talmud.MatAperture

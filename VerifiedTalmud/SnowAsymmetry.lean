import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SnowAsymmetry
open Catalog
set_option autoImplicit false

def effects (t n u : Nat) := (0<t ∧ t<n ∧ u=t)

def attribution15 : List String := ["תא", "שמע", "ושל", "בית", "מונבז", "המלך", "היו", "עושין", "ג'", "דברים", "ומזכירין", "אותן", "לשבח", "היו", "משמשין", "מטותיהם", "ביום", "ובודקין", "מטותיהם", "במילא", "פרהבא", "ונוהגין", "טומאה", "וטהרה", "בשלגים", "קתני", "מיהא", "משמשין", "מטותיהן", "ביום"]

def participant (p : Person) : Bool :=
  if p = «munbaz» then decide ((attribution15.drop 4).take 2 = ["מונבז", "המלך"]) else
  false

theorem partial_result (t n u : Nat) (x : effects t n u) : (participant «munbaz» = true) ∧
    (0<n-u ∧ n-u+t=n) := by
  refine ⟨by decide, ?_⟩
  unfold effects at *
  grind

theorem purification (t n u : Nat) (x : effects t n u) (k : Nat) (h : 0<k ∧ k<u) : (participant «munbaz» = true) ∧
    (0<u-k ∧ u-k<n) := by
  refine ⟨by decide, ?_⟩
  unfold effects at *
  grind

end Talmud.SnowAsymmetry

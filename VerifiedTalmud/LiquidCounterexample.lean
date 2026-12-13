import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 16b:1. Samuel bar Ami's objection, Zeira's restriction and the accepted distinction in 16b:2–3.
MODEL: Test the proposed sufficient condition against a single negative case.
-/
namespace Talmud.LiquidCounterexample
open Catalog

def objection (v : Person) (poured susceptible : Prop) :=
  v = «rebbi-samuel-b-immi» ∧ poured ∧ ¬ susceptible

theorem restrict (p s eligible : Prop) (h : objection «rebbi-samuel-b-immi» p s) :
    (p ∧ eligible → s) ↔ ¬ eligible := by
  obtain ⟨_,hp,hs⟩ := h
  grind

theorem asymmetric (p s : Prop) (h : objection «rebbi-samuel-b-immi» p s) :
    ¬ (p → s) ∧ (s → p) := by
  exact ⟨fun f => h.2.2 (f h.2.1),fun _ => h.2.1⟩

end Talmud.LiquidCounterexample

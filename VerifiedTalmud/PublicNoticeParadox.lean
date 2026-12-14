import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 40a:1-4. Rabbi’s public ignorance explanation faces Rava’s reply to the market proposal.
MODEL: Distinguish the obligation from public implementation. Treat initial ignorance as blocking implementation until remedied. In the proposed trial require successful instruction without increased public astonishment. Rava supplies increased astonishment, not a verdict on actual learning.
-/
namespace Talmud.PublicNoticeParadox
open Catalog

def test (v w : Person) (i l a d : Prop) := v=«rabi» ∧ w=«rava» ∧ ((d ↔ ((¬i ∨ l) ∧ ¬a)))

theorem criterion (i l d : Prop) (h : test «rabi» «rava» i l True d) :
    ¬d ∧ test «rabi» «rava» i (¬l) True d := by
  simp [test,«rabi»,«rava»] at * <;> grind

theorem boundary (i a : Prop) :
    test «rabi» «rava» i False a False ∧ test «rabi» «rava» i True a True ↔ i ∧ ¬a := by
  simp [test,«rabi»,«rava»] at * <;> grind

end Talmud.PublicNoticeParadox

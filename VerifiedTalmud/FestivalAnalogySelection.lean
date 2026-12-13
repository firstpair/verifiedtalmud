import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 1:2:2. Tanḥum bar Ilai reports Rabbi Yose bar Ḥanina’s account of competing models for the offerings. The schools prefer individual status and recurring applicability respectively.
MODEL: Evaluate the two dimensions independently. The named pair transmits both readings.
-/
namespace Talmud.FestivalAnalogySelection
open Catalog

def test (v : Person) (speaker : Person) (individual recurring favorIndividual : Prop) := v=«rebbi-tanhum-b-ilai» ∧ speaker=«rabbi-yose-b-chanina» ∧ (favorIndividual ∧ individual ∨ ¬favorIndividual ∧ recurring)

theorem criterion (i r : Prop) :
    (test «rebbi-tanhum-b-ilai» «rabbi-yose-b-chanina» i r True ↔ test «rebbi-tanhum-b-ilai» «rabbi-yose-b-chanina» i r False) ↔ (i ↔ r) := by
  simp [test,«rebbi-tanhum-b-ilai»,«rabbi-yose-b-chanina»] at * <;> grind

theorem boundary (i r : Prop) :
    test «rebbi-tanhum-b-ilai» «rabbi-yose-b-chanina» i r True ∧ test «rebbi-tanhum-b-ilai» «rabbi-yose-b-chanina» (¬i) (¬r) False ↔ i ∧ ¬r := by
  simp [test,«rebbi-tanhum-b-ilai»,«rabbi-yose-b-chanina»] at * <;> grind

end Talmud.FestivalAnalogySelection

import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 4:8:7. Ada in Eleazar's name and Jeremiah in Abbahu's name disagree about tasting. In the market inspector example they isolate who returned the sample.
MODEL: the inspector has tasted and the liquid was put back. Follow the Hebrew, which twice names Abbahu.
-/
namespace Talmud.ReturnedSample
open Catalog

def restricts (reporter authority : Person) (inspectorReturned : Prop) :=
  (reporter = «rebbi-ada» ∧ authority = «rabbi-elazar-b-pedat» ∧ inspectorReturned) ∨
  (reporter = «rabbi-yirmeyah» ∧ authority = «rabbi-abahu»)

theorem controllingFact (self : Prop) :
    (restricts «rabbi-yirmeyah» «rabbi-abahu» self ∧
      ¬restricts «rebbi-ada» «rabbi-elazar-b-pedat» self) ↔ ¬self := by
  simp [restricts,«rabbi-yirmeyah»,«rebbi-ada»]

theorem distinguishingSample {X : Type} (r : X → Prop) :
    (∀ i, restricts «rebbi-ada» «rabbi-elazar-b-pedat» (r i) ↔
      restricts «rabbi-yirmeyah» «rabbi-abahu» (r i)) ↔ ¬∃ i, ¬r i := by
  simp [restricts,«rabbi-yirmeyah»,«rebbi-ada»]

theorem reportAlone :
    ¬∃ infer : Prop → Prop, ∀ p q b, restricts p q b →
      (infer b ↔ p = «rebbi-ada») := by
  rintro ⟨f,h⟩
  have a := h «rebbi-ada» «rabbi-elazar-b-pedat» True (Or.inl ⟨rfl,rfl,trivial⟩)
  have k := h «rabbi-yirmeyah» «rabbi-abahu» True (Or.inr ⟨rfl,rfl⟩)
  simp [«rebbi-ada»,«rabbi-yirmeyah»] at a k
  grind

end Talmud.ReturnedSample

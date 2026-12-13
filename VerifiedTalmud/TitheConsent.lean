import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 5:8:8–9. The list announces three cases but names only two.
MODEL: whether the Anatolian buyer's case belongs is a separate hypothesis.
Distinguish no advance request from absence of imputed permission.
-/

namespace Talmud.TitheConsent
open Catalog

def paymentImplies (speaker : Person) (paid consent : Prop) :=
  speaker = «rav-zera» ∧ (paid → consent)

def excluded (buyer : Person) (listed consent : Prop) :=
  buyer = «abba-the-anatolian» ∧ (listed → ¬consent)

theorem conditionalConclusion (listed paid : Prop) :
    (∀ c, paymentImplies «rav-zera» paid c →
      excluded «abba-the-anatolian» listed c → ¬paid) ↔ listed ∨ ¬paid := by
  unfold paymentImplies excluded
  constructor
  · intro h
    by_cases l : listed
    · exact Or.inl l
    · exact Or.inr (h True ⟨rfl, fun _ => trivial⟩ ⟨rfl, fun y => False.elim (l y)⟩)
  · grind

def ownership (report : Person) (paid owns : Prop) :=
  report = «rabbi-simon» ∧ (owns → paid)

theorem noTitle (c paid owns : Prop)
    (h : paymentImplies «rav-zera» paid c)
    (x : excluded «abba-the-anatolian» True c)
    (s : ownership «rabbi-simon» paid owns) :
    ¬owns := by
  exact fun own => x.2 trivial (h.2 (s.2 own))

theorem missingCase (p : Prop) :
    ∃ c, paymentImplies «rav-zera» p c ∧
      excluded «abba-the-anatolian» False c ∧ ownership «rabbi-simon» p p := by
  exact ⟨p, ⟨rfl,id⟩, ⟨rfl,fun h => h.elim⟩, ⟨rfl,id⟩⟩

end Talmud.TitheConsent

import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 78b:18-21. Rav Nahman replaces the outside-owner distinction with the consent distinction after the objection.
MODEL: Hold the additional payment and the joint outside-theft case fixed for the revision. The first flag selects the revision, o an outside owner and c partner consent. Exclude an internal partner theft from both grounds.
-/
namespace Talmud.PartnerConsentRevision
open Catalog

def test (v : Person) (r o c : Prop) := v=«rav-nachman-b-yaakov» ∧ (o ∧ (r → c))

theorem criterion (o c : Prop) :
    test «rav-nachman-b-yaakov» False o c ∧ ¬test «rav-nachman-b-yaakov» True o c ↔ o ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (o c : Prop) (q : test «rav-nachman-b-yaakov» False o c) :
    (test «rav-nachman-b-yaakov» True o c ↔ ¬test «rav-nachman-b-yaakov» True o (¬c)) ∧ ¬test «rav-nachman-b-yaakov» True False c := by
  simp [test] at * <;> grind

end Talmud.PartnerConsentRevision

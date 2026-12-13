import VerifiedTalmud.Catalog
/-! Bava Batra 91a:7–8 and 91b:3–4. DISPUTE: why were the three
leaders punished? The moral assessments are evaluated separately from a
price test. MODEL: flags record whether the cause cited in each account
is present, without claiming a necessary condition for punishment. -/
namespace Talmud.FamineWitnesses
open Catalog

def family (p : Person) := p = «elimelekh1» ∨ p = «mahlon» ∨ p = «chilion»

def criticism (speaker p : Person) (departed prayed : Bool) : Prop :=
  family p ∧ ((speaker = «shimon-bar-yochai» ∧ departed = true) ∨ (speaker = «rabbi-yehoshua-b-korha» ∧ prayed = false))

theorem diverge (p : Person) (d r : Bool) (h : family p) :
    (¬ (criticism «shimon-bar-yochai» p d r ↔ criticism «rabbi-yehoshua-b-korha» p d r)) ↔ d = r := by
  cases d <;> cases r <;> simp +decide [criticism,h]

theorem actual (p : Person) :
    (criticism «shimon-bar-yochai» p true false ∧ criticism «rabbi-yehoshua-b-korha» p true false) ↔
    p = «elimelekh1» ∨ p = «mahlon» ∨ p = «chilion» := by
  simp +decide [criticism,family]

theorem separate (p : Person) (h : p = «elimelekh1» ∨ p = «mahlon» ∨ p = «chilion») :
    criticism «shimon-bar-yochai» p true true ∧ ¬ criticism «rabbi-yehoshua-b-korha» p true true ∧
    criticism «rabbi-yehoshua-b-korha» p false false ∧ ¬ criticism «shimon-bar-yochai» p false false := by
  change family p at h
  simp +decide [criticism,h]

def report (via speaker : Person) (bran left : Bool) :=
  via = «rav-hiyya-b-avin» ∧ speaker = «rabbi-yehoshua-b-korha» ∧ (bran = true → left = false)

theorem shortage (b : Bool) : report «rav-hiyya-b-avin» «rabbi-yehoshua-b-korha» b true ↔ b=false := by
  cases b <;> simp [report]

theorem converse :
    (∃ b, report «rav-hiyya-b-avin» «rabbi-yehoshua-b-korha» b false ∧ b=true) ∧
    (∃ b, report «rav-hiyya-b-avin» «rabbi-yehoshua-b-korha» b false ∧ b=false) := by
  exact ⟨⟨true,by simp [report]⟩,⟨false,by simp [report]⟩⟩

theorem compatible :
    report «rav-hiyya-b-avin» «rabbi-yehoshua-b-korha» false true ∧ criticism «shimon-bar-yochai» «elimelekh1» true false ∧
    criticism «rabbi-yehoshua-b-korha» «elimelekh1» true false := by
  simp [report, criticism, family]

end Talmud.FamineWitnesses

import VerifiedTalmud.Catalog
/-! Jerusalem Bava Kamma 3:1:1–2. DISPUTE: conditions explaining
the pedestrian's exemption. The Hebrew includes אפילו אינה נתונה
על קרן זוית in Rabbi Eleazar's reply. No conclusion about a different
case where the pedestrian intentionally damages an object. -/
namespace Talmud.PublicJar
open Catalog

def scope (p : Person) (full corner : Bool) :=
  p=«rabbi-elazar-b-pedat» ∨ (p=«shmuel-(amora)» ∧ (full=true ∨ corner=true)) ∨ (p=«rav» ∧ full=true)

theorem first (f c : Bool) :
    (scope «shmuel-(amora)» f c ∧ ¬ scope «rav» f c) ↔ f=false ∧ c=true := by
  cases f <;> cases c <;> simp +decide [scope]

theorem second (f c : Bool) :
    (scope «rabbi-elazar-b-pedat» f c ∧ ¬ scope «shmuel-(amora)» f c) ↔ f=false ∧ c=false := by
  cases f <;> cases c <;> simp +decide [scope]

theorem unanimity (f c : Bool) :
    (scope «rav» f c ∧ scope «shmuel-(amora)» f c ∧ scope «rabbi-elazar-b-pedat» f c) ↔ f=true := by
  cases f <;> cases c <;> simp +decide [scope]

theorem chain (f c : Bool) :
    (scope «rav» f c → scope «shmuel-(amora)» f c) ∧ (scope «shmuel-(amora)» f c → scope «rabbi-elazar-b-pedat» f c) := by
  simp +decide [scope]; grind

theorem observe (a b c : Bool) :
    (scope «shmuel-(amora)» a b ↔ scope «shmuel-(amora)» a c) ↔ a=true ∨ b=c := by
  cases a <;> cases b <;> cases c <;> simp +decide [scope]

end Talmud.PublicJar

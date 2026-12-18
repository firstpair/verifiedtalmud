import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 43a:17. Rabbi Natan reports one versus two additional witnesses with an agent. The subsequent reversal swaps schools.
MODEL: Model the two minima without fixing which school owns each, assuming an agent can contribute at most one testimony.
-/
namespace Talmud.AgentWitnessDeficit
open Catalog

def test (v : Person) (c : Prop) (n : Nat) := v=«rabbi-natan-habavli» ∧ (2≤n ∨ c ∧ 1≤n)

def attribution17 : List String := ["הוא", "דאמר", "כי", "האי", "תנא", "דתניא", "רבי", "נתן", "אומר", "בית", "שמאי", "אומרים", "שליח", "ועד", "אחד", "וב\"ה", "אומרים", "שליח", "ושני", "עדים", "ורב", "כבית", "שמאי", "איפוך", "ורב", "אחא", "בריה", "דרבא", "מתני", "איפכא", "רב", "אמר", "אין", "שליח", "נעשה", "עד", "דבי", "ר'", "שילא", "אמרי", "שליח", "נעשה", "עד", "והילכתא", "שליח", "נעשה", "עד"]

def participant (p : Person) : Bool :=
  if p = «shammai» then decide ((attribution17.drop 9).take 2 = ["בית", "שמאי"]) else
  if p = «hillel» then decide ((attribution17.drop 15).take 1 = ["וב\"ה"]) else
  if p = «rav» then decide ((attribution17.drop 30).take 2 = ["רב", "אמר"]) else
  if p = «rav-aha-b-rava» then decide ((attribution17.drop 24).take 4 = ["ורב", "אחא", "בריה", "דרבא"]) else
  if p = «rava» then decide ((attribution17.drop 27).take 1 = ["דרבא"]) else
  if p = «rabbi-sheila» then decide ((attribution17.drop 36).take 3 = ["דבי", "ר'", "שילא"]) else
  false

theorem criterion (n : Nat) :
    (participant «shammai» = true ∧
     participant «hillel» = true ∧
     participant «rav» = true ∧
     participant «rav-aha-b-rava» = true ∧
     participant «rava» = true ∧
     participant «rabbi-sheila» = true) ∧
    (test «rabbi-natan-habavli» True n ∧ ¬test «rabbi-natan-habavli» False n ↔ n=1) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (n : Nat) :
    (participant «shammai» = true ∧
     participant «hillel» = true ∧
     participant «rav» = true ∧
     participant «rav-aha-b-rava» = true ∧
     participant «rava» = true ∧
     participant «rabbi-sheila» = true) ∧
    (test «rabbi-natan-habavli» True n ↔ test «rabbi-natan-habavli» False (n+1)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.AgentWitnessDeficit

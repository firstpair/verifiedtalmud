import VerifiedTalmud.Catalog
/-! 74a:4. Even one prohibited animal among ten thousand forbids them all. The first flag marks applying Rav’s principle that the one lost is the prohibited one, the second that an animal of the mixture died. Together they would permit the rest, contrary to the mishna. -/
namespace Talmud.OneInTenThousandAndTheDeadAnimal
open Catalog

def words : List String := ["איתיביה", "רבא", "לרב", "נחמן", "אפילו", "אחת", "בריבוא", "ימותו", "כולן", "אמאי", "נימא", "דמית", "איסורא", "מית"]

abbrev allDie (prohibited : Nat) : Bool := decide (1 ≤ prohibited)
abbrev restPermitted (ravPrinciple oneDied : Bool) : Bool := ravPrinciple && oneDied

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["איתיביה", "רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["לרב", "נחמן"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 4).take 5 = ["אפילו", "אחת", "בריבוא", "ימותו", "כולן"]) ∧
    (p = 1 → allDie p = true) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  decide

theorem consequence (r d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 10).take 4 = ["נימא", "דמית", "איסורא", "מית"]) ∧
    (restPermitted r d = true ↔ (r = true ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

end Talmud.OneInTenThousandAndTheDeadAnimal

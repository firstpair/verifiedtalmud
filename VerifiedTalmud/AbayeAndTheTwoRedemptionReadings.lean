import VerifiedTalmud.Catalog
import VerifiedTalmud.MasterAcquiredForHimself
/-! 30a:20. Abaye’s exchange continues at 30b:1. The question admits both readings. In this argument a further premise about the Torah’s leniency is needed. The answer in 30b:2 denies the master finer bread while the servant receives coarse bread. In the binary comparison the requirement is violated in precisely that case. -/
namespace Talmud.AbayeAndTheTwoRedemptionReadings
open Catalog

def words : List String := ["אמר", "אביי"]

abbrev readings1399 := Talmud.MasterAcquiredForHimself.readLeniently
abbrev treatment1399 := Talmud.MasterAcquiredForHimself.equalTreatment
abbrev challenge1399 := (Talmud.MasterAcquiredForHimself.paragraph1.drop 10).take 6

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 2 = ["אמר", "אביי"]) ∧
    (challenge1399 = ["איכא","למידרשינהו","לקולא","ואיכא","למידרשינהו","לחומרא"] ∧ (readings1399 l true = true ↔ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (m s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 2 = ["אמר", "אביי"]) ∧
    (treatment1399 m s = false ↔ m = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

end Talmud.AbayeAndTheTwoRedemptionReadings

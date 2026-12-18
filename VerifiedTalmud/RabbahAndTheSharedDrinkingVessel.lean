import VerifiedTalmud.Catalog
import VerifiedTalmud.StreamAndSpoutedCup
/-! 73a:1. Assume mixed participation and apply the rule in 72b:11. The variant reports Rabba bar Rav Huna drinking but does not say who stopped first. Test only his own conduct. If the account reports permission for others alone, it places no constraint on his own stopping order. -/
namespace Talmud.RabbahAndTheSharedDrinkingVessel
open Catalog

def words : List String := ["איכא", "דאמרי", "רבה", "בר", "רב", "הונא", "גופיה", "אישתי", "בקנישקנין:"]

abbrev fits1386 (personal first : Bool) := !personal || Talmud.StreamAndSpoutedCup.cupPermitted first

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 2).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 2).take 7 = ["רבה", "בר", "רב", "הונא", "גופיה", "אישתי", "בקנישקנין:"]) ∧
    (fits1386 true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 0).take 2 = ["איכא", "דאמרי"]) ∧
    (fits1386 false f ≠ fits1386 true f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RabbahAndTheSharedDrinkingVessel

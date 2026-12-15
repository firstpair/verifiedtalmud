import VerifiedTalmud.Catalog
/-! 18a:13–14. The first flag marks a private domain, the second that the creature was found apart. Among them, a private domain makes the doubt impure, a public one pure. Follow the majority: nine frogs against one creeping animal, so he is pure. -/
namespace Talmud.NineFrogsAndOneCreepingAnimal
open Catalog

def paragraph13 : List String := ["והאיכא", "תשע", "צפרדעין", "ושרץ", "אחד", "ביניהם", "ונגע", "באחד", "מהן", "ואינו", "יודע", "באיזה", "מהן", "נגע", "ברה\"י", "ספקו", "טמא", "ברה\"ר", "ספקו", "טהור"]
def paragraph14 : List String := ["ובנמצא", "הלך", "אחר", "הרוב"]

def words : List String := paragraph13 ++ paragraph14
abbrev impure (privateDomain separated : Bool) : Bool := privateDomain && !separated
abbrev majorityPure (frogs creeping : Nat) : Bool := decide (creeping < frogs)

theorem textualCase (p : Bool) :
    ((words.drop 14).take 6 = ["ברה\"י", "ספקו", "טמא", "ברה\"ר", "ספקו", "טהור"]) ∧
    (impure p false = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    ((words.drop 20).take 4 = ["ובנמצא", "הלך", "אחר", "הרוב"]) ∧
    (majorityPure 9 1 = true ∧ impure true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NineFrogsAndOneCreepingAnimal

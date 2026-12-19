import VerifiedTalmud.Catalog
/-! 47b:19. For an accessory such as a shroud, the heifer is the wrong comparison because it is itself consecrated. Rava compares one accessory to another, excluding the principal sacred object. This concerns eligibility for comparison alone. The continuation is 48a:1. -/
namespace Talmud.RavaAccessoryAnalogy
open Catalog

def words : List String := ["ורבא", "מאי", "טעמא", "לא", "גמר", "מעגלה", "ערופה", "אמר", "לך"]

def context48ap1 : List String := ["משמשין", "ממשמשין", "גמרינן", "לאפוקי", "עגלה", "ערופה", "דהיא", "גופה", "קדושה"]
def eligibleSource (accessory intrinsicallySacred : Bool) : Bool := accessory && !intrinsicallySacred

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["ורבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 9 = ["ורבא", "מאי", "טעמא", "לא", "גמר", "מעגלה", "ערופה", "אמר", "לך"]) ∧
    ((context48ap1.drop 0).take 9 = ["משמשין", "ממשמשין", "גמרינן", "לאפוקי", "עגלה", "ערופה", "דהיא", "גופה", "קדושה"] ∧ (eligibleSource false true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (accessory intrinsicallySacred : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 9 = ["ורבא", "מאי", "טעמא", "לא", "גמר", "מעגלה", "ערופה", "אמר", "לך"]) ∧
    ((context48ap1.drop 0).take 9 = ["משמשין", "ממשמשין", "גמרינן", "לאפוקי", "עגלה", "ערופה", "דהיא", "גופה", "קדושה"] ∧ (eligibleSource accessory intrinsicallySacred = true ↔ accessory = true ∧ intrinsicallySacred = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases accessory <;> cases intrinsicallySacred <;> decide

end Talmud.RavaAccessoryAnalogy

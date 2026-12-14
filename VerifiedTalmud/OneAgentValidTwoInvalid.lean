import VerifiedTalmud.Catalog
/-! 15a:14. The number counts the agents who make the declaration. Rava starts from the case in which one agent’s declaration validates the bill of divorce. The first flag marks validity with one declarer, the second invalidity with two. A ruling that makes the bill valid with one agent and invalid with two would be absurd, so Rava rejects it. -/
namespace Talmud.OneAgentValidTwoInvalid
open Catalog

def words : List String := ["מתקיף", "לה", "רבא", "מי", "איכא", "מידי", "דאילו", "אמר", "חד", "כשר", "השתא", "דאיכא", "תרי", "פסול", "אלא", "אמר", "רבא", "אפי'"]

abbrev validWith (agents : Nat) : Bool := decide (1 ≤ agents)
abbrev absurd (validWithOne invalidWithTwo : Bool) := validWithOne && invalidWithTwo

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["מתקיף", "לה", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 3).take 7 = ["מי", "איכא", "מידי", "דאילו", "אמר", "חד", "כשר"]) ∧
    (validWith 1 = true ∧ validWith 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 4 = ["השתא", "דאיכא", "תרי", "פסול"]) ∧
    (absurd true true = true ∧ absurd false t = false ∧ absurd o false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases o <;> decide

end Talmud.OneAgentValidTwoInvalid

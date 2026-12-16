import VerifiedTalmud.Catalog
/-! 38b:1. Ben Azzai’s maxim continues from 38a. Represent a designated portion by its owner number and impose his rule on each receipt. Two recipients of that portion must coincide. Model the immediate succession described in the aligned explanation. At the shared boundary the first reign ends and the next begins. Every instant within the combined span belongs to exactly one. -/
namespace Talmud.BenAzzaiOnPortionsAndReigns
open Catalog

def words : List String := ["ומשלך", "יתנו", "לך", "אין", "אדם", "נוגע", "במוכן", "לחבירו", "ואין", "מלכות", "נוגעת", "בחברתה", "אפי'", "כמלא", "נימא"]

abbrev holds963 (start finish moment : Nat) := start ≤ moment ∧ moment < finish

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 0).take 3 = ["ומשלך", "יתנו", "לך"]) else
  false

theorem textualCase (a b owner : Nat) :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 0).take 8 = ["ומשלך", "יתנו", "לך", "אין", "אדם", "נוגע", "במוכן", "לחבירו"]) ∧
    (a = owner → b = owner → a = b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c t : Nat) :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 8).take 7 = ["ואין", "מלכות", "נוגעת", "בחברתה", "אפי'", "כמלא", "נימא"]) ∧
    (a ≤ t → t < c → (holds963 a b t ↔ ¬ holds963 b c t)) := by
  refine ⟨by decide, ?_⟩
  unfold holds963
  omega

end Talmud.BenAzzaiOnPortionsAndReigns

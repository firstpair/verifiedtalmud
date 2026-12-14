import VerifiedTalmud.Catalog
/-! 41a:15–16. “From the cattle” excludes a beast that lay with a person or was lain with (one exclusion), “from the herd” one worshipped, “from the flock” one set aside, and a second “from the flock” a goring animal: four. The flags mark testimony of one witness (or the owner) and testimony of two. With two witnesses the animal is stoned anyway; the verse is needed when there is only one. -/
namespace Talmud.ExcludedFromTheHerd
open Catalog

def paragraph15 : List String := ["דת\"ר", "(ויקרא", "א,", "ב)", "מן", "הבהמה", "להוציא", "רובע", "ונרבע", "מן", "הבקר", "להוציא", "את", "הנעבד", "מן", "הצאן", "להוציא", "את", "המוקצה", "ומן", "הצאן", "להוציא", "את", "הנוגח"]
def paragraph16 : List String := ["הני", "בני", "קטלא", "נינהו", "ע\"פ", "עד", "אחד", "או", "ע\"פ", "הבעלים"]

def words : List String := paragraph15 ++ paragraph16
abbrev exclusions (a b c d : Nat) : Nat := a + b + c + d
abbrev needsVerse (oneWitness twoWitnesses : Bool) : Bool := oneWitness && !twoWitnesses

theorem textualCase (a b c d : Nat) :
    ((words.drop 4).take 5 = ["מן", "הבהמה", "להוציא", "רובע", "ונרבע"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → exclusions a b c d = 4) := by
  refine ⟨by decide, ?_⟩
  unfold exclusions
  omega

theorem consequence (o t : Bool) :
    ((words.drop 24).take 4 = ["הני", "בני", "קטלא", "נינהו"]) ∧
    (needsVerse o t = true ↔ o = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases t <;> decide

end Talmud.ExcludedFromTheHerd

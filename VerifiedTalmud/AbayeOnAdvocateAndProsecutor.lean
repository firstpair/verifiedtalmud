import VerifiedTalmud.Catalog
/-! 5a:4–5. A betrothal deed and a divorce deed differ in their words, but the coin is the same coin; the flags mark the same object serving both and different words. Abaye: shall the advocate become the prosecutor? Anyone the model marks as making this argument is he. -/
namespace Talmud.AbayeOnAdvocateAndProsecutor
open Catalog

def paragraph4 : List String := ["אמר", "אביי", "יאמרו", "כסף", "מכניס", "כסף", "מוציא", "סניגור", "יעשה", "קטיגור", "אי", "הכי", "שטר", "נמי", "יאמרו", "שטר", "מוציא", "שטר", "מכניס", "קטיגור", "יעשה", "סניגור"]
def paragraph5 : List String := ["מילי", "דהאי", "שטרא", "לחוד", "ומילי", "דהאי", "שטרא", "לחוד", "הכא", "נמי", "האי", "כספא", "לחוד", "והאי", "כספא", "לחוד", "טיבעא", "מיהא", "חד", "הוא"]

def words : List String := paragraph4 ++ paragraph5
abbrev objection (sameObject differentWords : Bool) : Bool := sameObject && !differentWords
abbrev argued (p : Person) : Bool := decide (p = «abaye»)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 38).take 4 = ["טיבעא", "מיהא", "חד", "הוא"]) ∧
    (objection true false = true ∧ objection s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 7).take 3 = ["סניגור", "יעשה", "קטיגור"]) ∧
    (∀ p : Person, argued p = true → p = «abaye») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.AbayeOnAdvocateAndProsecutor

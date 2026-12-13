import VerifiedTalmud.Catalog
/-! 51b:2. Once the combined depth meets the stated threshold, exactly one of shared liability and sole liability of the last digger applies in this model. When the first contribution falls short, the smallest additional depth that activates the last-digger case is the remaining difference. -/
namespace Talmud.ZevidAndTheFirstDigger
open Catalog

def words : List String := ["אמר", "רב", "זביד", "הא", "והא", "רבנן", "עד", "כאן", "לא", "קאמרי", "רבנן", "אחרון", "חייב", "אלא", "היכא", "דלא", "עבד", "קמא", "שיעור", "מיתה", "אבל", "היכא", "דעבד", "קמא", "שיעור", "מיתה", "אפילו", "רבנן", "מודו", "דכולן", "חייבין"]

def shares (threshold first added : Nat) := threshold ≤ first + added ∧ threshold ≤ first
def lastAlone (threshold first added : Nat) := threshold ≤ first + added ∧ first < threshold

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 1).take 2 = ["רב", "זביד"]) else
  false

theorem textualCase (t f a : Nat) :
    (inPassage «rav-zevid» = true ∧
     (words.drop 11).take 9 = ["אחרון", "חייב", "אלא", "היכא", "דלא", "עבד", "קמא", "שיעור", "מיתה"] ∧
     (words.drop 21).take 10 = ["היכא", "דעבד", "קמא", "שיעור", "מיתה", "אפילו", "רבנן", "מודו", "דכולן", "חייבין"]) ∧
    (t ≤ f + a → (shares t f a ↔ ¬lastAlone t f a)) := by
  refine ⟨by decide, ?_⟩
  unfold shares lastAlone
  omega

theorem consequence (t f a : Nat) :
    (inPassage «rav-zevid» = true ∧
     (words.drop 6).take 14 = ["עד", "כאן", "לא", "קאמרי", "רבנן", "אחרון", "חייב", "אלא", "היכא", "דלא", "עבד", "קמא", "שיעור", "מיתה"]) ∧
    (f < t → (lastAlone t f a ↔ t - f ≤ a)) := by
  refine ⟨by decide, ?_⟩
  unfold lastAlone
  omega

end Talmud.ZevidAndTheFirstDigger

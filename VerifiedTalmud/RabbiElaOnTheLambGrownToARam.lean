import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 96b:6. The two numbers are the stolen item’s value at the robbery and its value now. Every robber pays the value at the time of the robbery. The flags mark that the animal changed and that the change happened in the thief’s possession. Rabbi Ela (רבי אילעא, the Amora) says such a change acquires it, so the thief slaughters and sells his own. -/
namespace Talmud.RabbiElaOnTheLambGrownToARam
open Catalog

def words : List String := ["זה", "הכלל", "כל", "הגזלנין", "משלמין", "כשעת", "הגזלה:", "(זה", "הכלל)", "לאתויי", "מאי", "לאתויי", "הא", "דאמר", "ר'", "אלעא", "גנב", "טלה", "ונעשה", "איל", "עגל", "ונעשה", "שור", "נעשה", "שינוי", "בידו", "וקנאו", "טבח", "ומכר", "שלו", "הוא", "טובח", "שלו", "הוא", "מוכר"]

abbrev payment (valueAtRobbery valueNow : Nat) : Nat := valueAtRobbery
abbrev acquired (changed inHisHands : Bool) : Bool := changed && inHisHands

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilaa» then decide ((words.drop 15).take 1 = ["אלעא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-ilaa» = true ∧
     (words.drop 2).take 5 = ["כל", "הגזלנין", "משלמין", "כשעת", "הגזלה:"]) ∧
    (payment a b = a) := by
  refine ⟨by decide, ?_⟩
  unfold payment
  omega

theorem consequence (c h : Bool) :
    (inPassage «rabbi-ilaa» = true ∧
     (words.drop 23).take 4 = ["נעשה", "שינוי", "בידו", "וקנאו"]) ∧
    (acquired c h = true ↔ c = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> decide

end Talmud.RabbiElaOnTheLambGrownToARam

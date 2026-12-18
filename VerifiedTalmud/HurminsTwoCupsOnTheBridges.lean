import VerifiedTalmud.Catalog
import VerifiedTalmud.HurminAndTheRiderBelow
/-! 73b:1. The subject of the verb meaning he jumped continues from 73a:11, which names Hurmin. Model the story in whole units, with each pour bounded by the available wine and no loss. For feasible pours the two original levels are restored exactly when the same quantity is poured back. The story does not specify equal transfers. -/
namespace Talmud.HurminsTwoCupsOnTheBridges
open Catalog

def words : List String := ["אתרי", "גישרי", "דרוגנג", "ושואר", "מהאי", "להאי", "ומהאי", "להאי", "ונקיט", "תרי", "מזגי", "דחמרא", "בידיה", "ומוריק", "מהאי", "להאי", "ומהאי", "להאי", "ולא", "נטפא", "ניטופתא", "לארעא", "ואותו", "היום", "(תהלים", "קז,", "כו)", "יעלו", "שמים", "ירדו", "תהומות", "הוה", "עד", "דשמעו", "בי", "מלכותא", "וקטלוהו"]

abbrev left1396 (a x y : Nat) := a-x+y
abbrev right1396 (b x y : Nat) := b+x-y
abbrev actor1396 := Talmud.HurminAndTheRiderBelow.kin.1

def inPassage (p : Person) : Bool :=
  if p = «hurmin-son-of-lilith» then decide ((words.drop 3).take 1 = ["ושואר"]) else
  false

theorem textualCase (a b x y : Nat) :
    (inPassage «hurmin-son-of-lilith» = true ∧
     (words.drop 8).take 14 = ["ונקיט", "תרי", "מזגי", "דחמרא", "בידיה", "ומוריק", "מהאי", "להאי", "ומהאי", "להאי", "ולא", "נטפא", "ניטופתא", "לארעא"]) ∧
    (actor1396 = «hurmin-son-of-lilith» ∧ (x ≤ a → y ≤ b+x → left1396 a x y + right1396 b x y = a+b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨rfl, ?_⟩
  unfold left1396 right1396
  omega

theorem consequence (a b x y : Nat) :
    (inPassage «hurmin-son-of-lilith» = true ∧
     (words.drop 13).take 5 = ["ומוריק", "מהאי", "להאי", "ומהאי", "להאי"]) ∧
    (x ≤ a → y ≤ b+x → ((left1396 a x y = a ∧ right1396 b x y = b) ↔ x = y)) := by
  refine ⟨by decide, ?_⟩
  unfold left1396 right1396
  omega

end Talmud.HurminsTwoCupsOnTheBridges

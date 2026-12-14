import VerifiedTalmud.Catalog
/-! 43a:7–9. The flags record whether the cloth is coarse and whether the ruling follows Abaye. Abaye requires a coarse cloth lest the touch increase the flow; Rava allows even a soft one, since what was uprooted is already uprooted. The flags record whether the limbs are quaking and whether the cloth is soft. Rava fears renewed heat only when the limbs are not quaking; at the moment of quaking a second heating is uncommon. -/
namespace Talmud.HoldingWithACloth
open Catalog

def paragraph7 : List String := ["אמר", "אביי", "במטלית", "עבה", "רבא", "אמר", "אפילו", "תימא", "במטלית", "רכה", "כיון", "דעקר", "עקר", "ואביי", "חייש", "דילמא", "אתי", "לאוסופי", "ורבא", "לאוסופי", "לא", "חייש"]
def paragraph8 : List String := ["והתניא", "למה", "זה", "דומה", "לנותן", "אצבע", "בעין", "שכל", "זמן", "שאצבע", "בעין", "מדמעת", "וחוזרת", "ומדמעת"]
def paragraph9 : List String := ["ורבא", "כל", "אחמומי", "והדר", "אחמומי", "בשעתא", "לא", "שכיח"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev permitted (coarseCloth abayeView : Bool) := coarseCloth || !abayeView
abbrev ravaConcern (limbsQuaking softCloth : Bool) := softCloth && !limbsQuaking

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 4).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 10 = ["אמר", "אביי", "במטלית", "עבה", "רבא", "אמר", "אפילו", "תימא", "במטלית", "רכה"]) ∧
    (permitted c true = c ∧ permitted c false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (q s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 37).take 7 = ["כל", "אחמומי", "והדר", "אחמומי", "בשעתא", "לא", "שכיח"]) ∧
    (ravaConcern q s = true ↔ s = true ∧ q = false) := by
  refine ⟨by decide, ?_⟩
  cases q <;> cases s <;> decide

end Talmud.HoldingWithACloth

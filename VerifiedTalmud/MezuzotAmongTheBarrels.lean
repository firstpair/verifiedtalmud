import VerifiedTalmud.Catalog
/-! 19b:19–20. For one, Rav Nahman attributes the mezuza to the throw. Multiple copies support an earlier presence. The model records the inference alone. Use the two counts explicitly offered. None indicates a count outside the modeled examples. -/
namespace Talmud.MezuzotAmongTheBarrels
open Catalog

def paragraph19 : List String := ["ההוא", "גברא", "דזרק", "לה", "גיטא", "לדביתהו", "לביני", "דני", "אשתכח", "מזוזתא", "אמר", "רב", "נחמן", "מזוזתא", "ביני", "דני", "לא", "שכיחא"]
def paragraph20 : List String := ["וה\"מ", "דאשתכח", "חדא", "אבל", "ב'", "ג'", "מדהא", "הואי", "הא", "נמי", "הואי", "וגיטא", "אימור", "עכברים", "שקלוה"]

def words : List String := paragraph19 ++ paragraph20
inductive Explanation where | thrownMezuza | priorMezuzot deriving DecidableEq
abbrev inferFromCount : Nat → Option Explanation
  | 1 => some .thrownMezuza
  | 2 | 3 => some .priorMezuzot
  | _ => none

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 10).take 3 = ["אמר", "רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 8).take 2 = ["אשתכח", "מזוזתא"] ∧
     (words.drop 13).take 5 = ["מזוזתא", "ביני", "דני", "לא", "שכיחא"] ∧
     (words.drop 18).take 3 = ["וה\"מ", "דאשתכח", "חדא"]) ∧
    (inferFromCount 1 = some .thrownMezuza ∧ inferFromCount 2 = some .priorMezuzot) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 21).take 8 = ["אבל", "ב'", "ג'", "מדהא", "הואי", "הא", "נמי", "הואי"] ∧
     (words.drop 29).take 4 = ["וגיטא", "אימור", "עכברים", "שקלוה"]) ∧
    (inferFromCount n = some .priorMezuzot ↔ n = 2 ∨ n = 3) := by
  refine ⟨by decide, ?_⟩
  match n with
  | 0 | 1 | 2 | 3 => decide
  | n+4 => simp [inferFromCount]

end Talmud.MezuzotAmongTheBarrels

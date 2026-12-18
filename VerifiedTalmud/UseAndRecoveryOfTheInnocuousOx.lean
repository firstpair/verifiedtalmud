import VerifiedTalmud.Catalog
/-! 33b:14–17. Track interim plowing use, nominal redemption under Rabbi Abbahu’s teaching, and recovery from meat. These are the distinctive effects discussed here. The recipient of a gift gets the same interim use as a buyer. The verse preserves recourse to the proceeds even when the ox is no longer alive. -/
namespace Talmud.UseAndRecoveryOfTheInnocuousOx
open Catalog

def paragraph14 : List String := ["אמר", "מר", "מכרו", "מכור", "לרדיא"]
def paragraph15 : List String := ["הקדישו", "מוקדש", "משום", "דרבי", "אבהו"]
def paragraph16 : List String := ["שחטו", "ונתנו", "במתנה", "מה", "שעשה", "עשוי", "בשלמא", "נתנו", "במתנה", "מה", "שעשה", "עשוי", "לרדיא", "אלא", "שחטו", "ליתי", "ולשתלם", "מבשריה"]
def paragraph17 : List String := ["דתניא", "חי", "אין", "לי", "אלא", "חי", "שחטו", "מנין", "ת\"ל", "ומכרו", "את", "השור", "מ\"מ"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
inductive Act1370 where
  | sale | gift | dedicate | slaughter
  deriving DecidableEq
open Act1370
abbrev effects1370 (a : Act1370) := match a with
  | sale | gift => (true,false,false)
  | dedicate => (false,true,false)
  | slaughter => (false,false,true)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 8).take 2 = ["דרבי", "אבהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 2).take 3 = ["מכרו", "מכור", "לרדיא"] ∧
     (words.drop 5).take 5 = ["הקדישו", "מוקדש", "משום", "דרבי", "אבהו"]) ∧
    ((effects1370 sale).1 = true ∧ (effects1370 dedicate).2.1 = true ∧ effects1370 sale ≠ effects1370 dedicate) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 17).take 6 = ["נתנו", "במתנה", "מה", "שעשה", "עשוי", "לרדיא"] ∧
     (words.drop 34).take 7 = ["שחטו", "מנין", "ת\"ל", "ומכרו", "את", "השור", "מ\"מ"]) ∧
    (effects1370 gift = effects1370 sale ∧ (effects1370 slaughter).2.2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UseAndRecoveryOfTheInnocuousOx

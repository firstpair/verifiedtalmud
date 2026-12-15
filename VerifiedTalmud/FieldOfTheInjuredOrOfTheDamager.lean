import VerifiedTalmud.Catalog
/-! 6b:19–20. The first flag marks Rabbi Yishmael’s view, the second the verbal analogy between the two mentions of “field”. Through it the payment is measured by the injured party’s best land. He reads “his field” as the damager’s, so the payment is not measured by the injured party’s land. -/
namespace Talmud.FieldOfTheInjuredOrOfTheDamager
open Catalog

def paragraph19 : List String := ["מ\"ט", "דרבי", "ישמעאל", "נאמר", "שדה", "למטה", "ונאמר", "שדה", "למעלה", "מה", "שדה", "האמור", "למעלה", "דניזק", "אף", "שדה", "האמור", "למטה", "דניזק"]
def paragraph20 : List String := ["ורבי", "עקיבא", "מיטב", "שדהו", "ומיטב", "כרמו", "ישלם", "דהאיך", "דקא", "משלם"]

def words : List String := paragraph19 ++ paragraph20
abbrev measuredByInjured (yishmaelView verbalAnalogy : Bool) : Bool := yishmaelView && verbalAnalogy

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 2 = ["דרבי", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 19).take 2 = ["ורבי", "עקיבא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 10 = ["מה", "שדה", "האמור", "למעלה", "דניזק", "אף", "שדה", "האמור", "למטה", "דניזק"]) ∧
    (measuredByInjured true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 21).take 8 = ["מיטב", "שדהו", "ומיטב", "כרמו", "ישלם", "דהאיך", "דקא", "משלם"]) ∧
    (measuredByInjured false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.FieldOfTheInjuredOrOfTheDamager

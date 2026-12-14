import VerifiedTalmud.Catalog
/-! 16b:14–16. The first flag says the dust came first, the second that the ruling follows Rabbi Shimon. The first tanna disqualifies it; Rabbi Shimon declares it fit. Rabbi Shimon of the baraita is taken to be Rabbi Shimon bar Yoḥai. Rabbi Shimon learns from the red heifer, where dust first is fit, that the same holds for the sota. Only dust first under the first tanna is unfit. -/
namespace Talmud.DustBeforeWaterForTheSota
open Catalog

def paragraph14 : List String := ["ת\"ר", "הקדים", "עפר", "למים", "פסול", "ור'", "שמעון", "מכשיר", "מ\"ט", "דרבי", "שמעון"]
def paragraph15 : List String := ["דכתיב", "(במדבר", "יט,", "יז)", "ולקחו", "לטמא", "מעפר", "שריפת", "החטאת", "ותניא", "אמר", "ר\"ש", "וכי", "עפר", "הוא", "והלא", "אפר", "הוא", "שינה", "הכתוב", "במשמעו", "לדון", "הימנו", "גזירה", "שוה", "נאמר", "כאן", "עפר", "ונאמר", "להלן", "עפר", "מה", "להלן", "עפר", "על", "גבי", "מים", "אף", "כאן", "עפר", "על", "גבי", "מים"]
def paragraph16 : List String := ["ומה", "כאן", "הקדים", "עפר", "למים", "כשר", "אף", "להלן", "הקדים", "עפר", "למים", "כשר"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev fitMixture (dustFirst shimonView : Bool) : Bool := !dustFirst || shimonView

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 6).take 1 = ["שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 4 = ["הקדים", "עפר", "למים", "פסול"]) ∧
    (fitMixture true false = false ∧ fitMixture true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 54).take 6 = ["ומה", "כאן", "הקדים", "עפר", "למים", "כשר"]) ∧
    (fitMixture a b = false ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DustBeforeWaterForTheSota

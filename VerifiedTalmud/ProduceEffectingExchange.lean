import VerifiedTalmud.Catalog
/-! 46b:4–5. The first flag marks a vessel, the second Rav Sheshet’s view that produce also effects exchange. The opposing view, that only vessels do, is attributed to Rav Naḥman by an abbreviation and is not linked. There is money that works like exchange: one who exchanges the value of an ox for a cow acquires it without pulling. The first flag marks such an exchange of value, the second pulling the animal. -/
namespace Talmud.ProduceEffectingExchange
open Catalog

def paragraph4 : List String := ["הניחא", "לרב", "ששת", "דאמר", "פירי", "עבדי", "חליפין", "אלא", "לר\"נ", "דאמר", "כלי", "אין", "אבל", "פירי", "לא", "עבדי", "חליפין", "מאי", "כיצד"]
def paragraph5 : List String := ["הכי", "קאמר", "יש", "דמים", "שהן", "כחליפין", "כיצד", "החליף", "דמי", "שור", "בפרה", "או", "דמי", "חמור", "בשור"]

def words : List String := paragraph4 ++ paragraph5
abbrev effectsExchange (isVessel sheshetView : Bool) := isVessel || sheshetView
abbrev acquiredByValue (valueExchanged pulled : Bool) := valueExchanged || pulled

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 1).take 2 = ["לרב", "ששת"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 3).take 4 = ["דאמר", "פירי", "עבדי", "חליפין"]) ∧
    (effectsExchange false true = true ∧ effectsExchange false false = false ∧ effectsExchange true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 21).take 4 = ["יש", "דמים", "שהן", "כחליפין"]) ∧
    (acquiredByValue true p = true ∧ acquiredByValue false false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ProduceEffectingExchange

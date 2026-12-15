import VerifiedTalmud.Catalog
/-! 106a:2–3. The first flag says the cup was tasted, the second that it holds the full measure. Rav Ashi says the two rulings are one. Because the cup of blessing needs its full measure; a cup not tasted is fit when it holds it. -/
namespace Talmud.TastedCupAndTheMeasureOfTheCupOfBlessing
open Catalog

def paragraph2 : List String := ["רב", "אשי", "אמר", "טעמו", "פגמו", "וכוס", "של", "ברכה", "צריך", "שיעור", "חדא", "מילתא", "היא"]
def paragraph3 : List String := ["וה\"ק", "מ\"ט", "טעמו", "פגמו", "משום", "דכוס", "של", "ברכה", "צריך", "שיעור"]

def words : List String := paragraph2 ++ paragraph3
abbrev fitCup (tasted fullMeasure : Bool) : Bool := !tasted && fullMeasure

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 10 = ["טעמו", "פגמו", "וכוס", "של", "ברכה", "צריך", "שיעור", "חדא", "מילתא", "היא"]) ∧
    (fitCup true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 15).take 8 = ["טעמו", "פגמו", "משום", "דכוס", "של", "ברכה", "צריך", "שיעור"]) ∧
    (fitCup false m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TastedCupAndTheMeasureOfTheCupOfBlessing

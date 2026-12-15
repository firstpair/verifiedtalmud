import VerifiedTalmud.Catalog
/-! 52a:6–7. The flags mark that we follow Rava and that the enhancement came between the levirate marriage and the division. Abaye says the yavam is excluded only for gains between the death and the levirate marriage; once he has “risen in his brother’s name” he takes later gains. The flags are as before. Rava compares the yavam to a firstborn, who has nothing before the division, so under Rava he never takes the gain, and under either view he does not take gains made before the levirate marriage. -/
namespace Talmud.YavamAndTheEnhancementAfterYibum
open Catalog

def paragraph6 : List String := ["ולא", "את", "היבם:", "מ\"ט", "בכור", "קרייה", "רחמנא", "אמר", "אביי", "ל\"ש", "אלא", "בשבח", "ששבחו", "נכסים", "בין", "מיתה", "ליבום", "אבל", "דבין", "יבום", "לחלוקה", "שקיל", "מ\"ט", "(דברים", "כה,", "ו)", "יקום", "על", "שם", "אחיו", "המת", "אמר", "רחמנא", "והרי", "קם"]
def paragraph7 : List String := ["רבא", "אמר", "אפי'", "דבין", "יבום", "לחלוקה", "נמי", "לא", "שקיל", "מ\"ט", "כבכור", "מה", "בכור", "אין", "לו", "קודם", "חלוקה", "אף", "יבם", "נמי", "אין", "לו", "קודם", "חלוקה:"]

def words : List String := paragraph6 ++ paragraph7
abbrev yavamTakesGain (ravaView afterYibum : Bool) : Bool := !ravaView && afterYibum

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 8).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 35).take 1 = ["רבא"]) else
  false

theorem textualCase (r a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 26).take 9 = ["יקום", "על", "שם", "אחיו", "המת", "אמר", "רחמנא", "והרי", "קם"]) ∧
    (yavamTakesGain r a = true ↔ r = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

theorem consequence (r a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 52).take 6 = ["אף", "יבם", "נמי", "אין", "לו", "קודם"]) ∧
    (yavamTakesGain true a = false ∧ yavamTakesGain r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

end Talmud.YavamAndTheEnhancementAfterYibum

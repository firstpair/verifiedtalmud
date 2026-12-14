import VerifiedTalmud.Catalog
/-! 28a:18–20. The flags mark the coins designated for the sin offering and that he became rich. He adds to the sin-offering coins and brings the rich man’s offering, but not from the burnt-offering coins. A rich man who defiled the Temple and brought a poor man’s offering has not fulfilled his obligation. -/
namespace Talmud.BecameRichAfterSettingAside
open Catalog

def paragraph18 : List String := ["אמר", "אלו", "לחטאתי", "ואלו", "לעולתי", "מוסיף", "ומביא", "חובתו", "מדמי", "חטאתו", "ואין", "מוסיף", "ומביא", "מדמי", "עולתו"]
def paragraph19 : List String := ["והא", "הכא", "דליכא", "לא", "לקיחה", "ולא", "עשייה", "וקתני", "מביא", "חובתו", "מדמי", "חטאתו", "ולא", "מדמי", "עולתו"]
def paragraph20 : List String := ["א\"ר", "ששת", "ותסברא", "מתניתא", "מתקנתא", "היא", "דקתני", "והעשיר", "והא\"ר", "אלעזר", "א\"ר", "אושעיא", "מטמא", "מקדש", "עשיר", "שהביא", "קרבן", "עני", "לא", "יצא"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev canAddTo (sinOfferingFunds becameRich : Bool) : Bool := sinOfferingFunds && becameRich
abbrev fulfilled (rich broughtRichOffering : Bool) : Bool := !rich || broughtRichOffering

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 31).take 2 = ["ששת", "ותסברא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 39).take 1 = ["אלעזר"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 41).take 1 = ["אושעיא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 5).take 10 = ["מוסיף", "ומביא", "חובתו", "מדמי", "חטאתו", "ואין", "מוסיף", "ומביא", "מדמי", "עולתו"]) ∧
    (canAddTo true true = true ∧ canAddTo false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 42).take 8 = ["מטמא", "מקדש", "עשיר", "שהביא", "קרבן", "עני", "לא", "יצא"]) ∧
    (fulfilled true false = false ∧ fulfilled false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BecameRichAfterSettingAside

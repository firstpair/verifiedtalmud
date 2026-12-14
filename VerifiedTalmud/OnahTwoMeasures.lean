import VerifiedTalmud.Catalog
/-! 75a:11. Assume a day and a night of twelve hours each. The first report in Rabbi Yoḥanan’s name allows either. Half of each period together equals one whole period when day and night are equal. The reports then differ in placement, not in length. -/
namespace Talmud.OnahTwoMeasures
open Catalog

def words : List String := ["כמה", "עונה", "אמר", "רבי", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "או", "יום", "או", "לילה", "ר'", "חנא", "שאינה", "ואמרי", "לה", "ר'", "חנא", "בר", "שאינה", "אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "חצי", "יום", "וחצי", "לילה"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 4).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 1 = ["יוחנן"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 23).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (d n : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 9).take 4 = ["או", "יום", "או", "לילה"]) ∧
    (d = 12 → n = 12 → d = n) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d n : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 29).take 4 = ["חצי", "יום", "וחצי", "לילה"]) ∧
    (d = 12 → n = 12 → d/2 + n/2 = d) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OnahTwoMeasures

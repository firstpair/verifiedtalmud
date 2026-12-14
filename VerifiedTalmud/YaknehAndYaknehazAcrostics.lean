import VerifiedTalmud.Catalog
/-! 102b:6–8. Codes: 1 wine, 2 kiddush, 3 candle, 4 havdala, 5 the blessing of time. Abaye: wine, kiddush, time, candle, havdala; Rava: wine, kiddush, candle, havdala, time. Both have the same five blessings and begin with wine. Same codes. Rav: wine, kiddush, candle, havdala; Shmuel: wine, candle, havdala, kiddush. Kiddush is second for Rav and last for Shmuel. -/
namespace Talmud.YaknehAndYaknehazAcrostics
open Catalog

def paragraph6 : List String := ["והא", "יו\"ט", "ראשון", "דאית", "ליה", "ואמר", "אביי", "יקזנ\"ה", "ורבא", "אמר", "יקנה\"ז"]
def paragraph7 : List String := ["אלא", "הבדלה", "וקידוש", "חדא", "מילתא", "היא", "ברכת", "המזון", "וקידוש", "תרי", "מילי", "נינהו:"]
def paragraph8 : List String := ["גופא", "יום", "טוב", "שחל", "להיות", "אחר", "השבת", "רב", "אמר", "יקנ\"ה", "ושמואל", "אמר", "ינה\"ק"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev abayeOrder : List Nat := [1, 2, 5, 3, 4]
abbrev ravaOrder : List Nat := [1, 2, 3, 4, 5]
abbrev ravOrder : List Nat := [1, 2, 3, 4]
abbrev shmuelOrder : List Nat := [1, 3, 4, 2]

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 2 = ["ואמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 8).take 2 = ["ורבא", "אמר"]) else
  if p = «rav» then decide ((words.drop 30).take 2 = ["רב", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 33).take 2 = ["ושמואל", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 6 = ["ואמר", "אביי", "יקזנ\"ה", "ורבא", "אמר", "יקנה\"ז"]) ∧
    (abayeOrder.length = 5 ∧ ravaOrder.length = 5 ∧ abayeOrder.head? = ravaOrder.head? ∧ abayeOrder ≠ ravaOrder) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 30).take 6 = ["רב", "אמר", "יקנ\"ה", "ושמואל", "אמר", "ינה\"ק"]) ∧
    (ravOrder[1]? = some 2 ∧ shmuelOrder[3]? = some 2 ∧ ravOrder.length = shmuelOrder.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YaknehAndYaknehazAcrostics

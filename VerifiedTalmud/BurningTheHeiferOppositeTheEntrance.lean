import VerifiedTalmud.Catalog
/-! 113a:7–8. The first flag takes Rabbi Oshaya’s view, the second a burning opposite the entrance. Rabbi Yohanan disqualifies, comparing “burn” with “sprinkle”. Where she is slaughtered, she is burned, with no fixed line to the entrance. -/
namespace Talmud.BurningTheHeiferOppositeTheEntrance
open Catalog

def paragraph7 : List String := ["ואיתמר", "נמי)", "שרפה", "שלא", "כנגד", "הפתח", "רבי", "יוחנן", "אמר", "פסולה", "ור'", "אושעיא", "אמר", "כשרה", "ר'", "יוחנן", "אמר", "פסולה", "ושרף", "והזה"]
def paragraph8 : List String := ["ורבי", "אושעיא", "אמר", "כשרה", "(במדבר", "יט,", "ה)", "על", "פרשה", "ישרף", "מקום", "שפורשת", "למיתה", "שם", "תהא", "שריפתה"]

def words : List String := paragraph7 ++ paragraph8
abbrev heiferFit (oshayaView opposite : Bool) := oshayaView || opposite

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 11).take 1 = ["אושעיא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 2).take 8 = ["שרפה", "שלא", "כנגד", "הפתח", "רבי", "יוחנן", "אמר", "פסולה"]) ∧
    (heiferFit false false = false ∧ heiferFit o true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 30).take 6 = ["מקום", "שפורשת", "למיתה", "שם", "תהא", "שריפתה"]) ∧
    (heiferFit true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BurningTheHeiferOppositeTheEntrance

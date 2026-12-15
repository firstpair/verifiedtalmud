import VerifiedTalmud.Catalog
/-! 33b:12–13. Kinds are numbered 0 field, 1 open lot, 2 city. In the cities of the Levites no area may be turned into another kind. Kinds are numbered 0 field, 1 open lot, 2 city. A field may become a lot and a lot a city, but not the reverse, so that the cities of Israel are not ruined. Plain Rabbi Elazar commenting on a mishna is taken to be the Amora Rabbi Elazar ben Pedat. -/
namespace Talmud.ConvertingFieldsLotsAndCities
open Catalog

def paragraph12 : List String := ["מתני׳", "אין", "עושין", "שדה", "מגרש", "ולא", "מגרש", "שדה", "ולא", "מגרש", "עיר", "ולא", "עיר", "מגרש"]
def paragraph13 : List String := ["אמר", "רבי", "אלעזר", "במה", "דברים", "אמורים", "בערי", "הלוים", "אבל", "בערי", "ישראל", "עושין", "שדה", "מגרש", "(ולא)", "מגרש", "שדה", "מגרש", "עיר", "ולא", "עיר", "מגרש", "שלא", "יחריבו", "את", "ערי", "ישראל", "הכהנים", "והלוים", "מוכרין", "לעולם", "וגואלין", "לעולם", "שנאמר", "(ויקרא", "כה,", "לב)", "גאולת", "עולם", "תהיה", "ללוים:"]

def words : List String := paragraph12 ++ paragraph13
abbrev israeliteConvert (fromKind toKind : Nat) : Bool := (fromKind == 0 && toKind == 1) || (fromKind == 1 && toKind == 2)
abbrev leviteConvert (fromKind toKind : Nat) : Bool := fromKind == toKind

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 15).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 1).take 7 = ["אין", "עושין", "שדה", "מגרש", "ולא", "מגרש", "שדה"]) ∧
    (leviteConvert 0 1 = false ∧ leviteConvert 1 0 = false ∧ leviteConvert 1 2 = false ∧ leviteConvert 2 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 22).take 6 = ["אבל", "בערי", "ישראל", "עושין", "שדה", "מגרש"]) ∧
    (israeliteConvert 0 1 = true ∧ israeliteConvert 1 0 = false ∧ israeliteConvert 1 2 = true ∧ israeliteConvert 2 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConvertingFieldsLotsAndCities

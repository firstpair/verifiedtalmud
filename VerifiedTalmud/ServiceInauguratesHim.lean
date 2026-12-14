import VerifiedTalmud.Catalog
/-! 12b:1–2. The flags record a vessel made by Moses, its anointing, and its use in the service. The same rule is applied to the substitute High Priest, whose service inaugurates him. Each flag records whether one of the two holds that the belt is of wool and linen together. The report does not say who held which view. -/
namespace Talmud.ServiceInauguratesHim
open Catalog

def paragraph1 : List String := ["עבודתו", "מחנכתו", "מי", "לא", "תניא", "כל", "הכלים", "שעשה", "משה", "משיחתן", "מקדשתן", "מכאן", "ואילך", "עבודתן", "מחנכתן", "הכא", "נמי", "עבודתו", "מחנכתו"]
def paragraph2 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "אבנטו", "של", "כהן", "הדיוט", "רבי", "ורבי", "אלעזר", "ברבי", "שמעון", "חד", "אמר", "של", "כלאים", "וחד", "אמר", "של", "בוץ"]

def words : List String := paragraph1 ++ paragraph2
abbrev consecrated (madeByMoses anointed used : Bool) := if madeByMoses then anointed else used
abbrev beltDispute (firstSaysMixed secondSaysMixed : Bool) := firstSaysMixed != secondSaysMixed

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 7).take 2 = ["שעשה", "משה"]) else
  if p = «rav-dimi» then decide ((words.drop 21).take 2 = ["רב", "דימי"]) else
  if p = «rabi» then decide ((words.drop 28).take 2 = ["רבי", "ורבי"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 30).take 3 = ["אלעזר", "ברבי", "שמעון"]) else
  false

theorem textualCase (a u : Bool) :
    (inPassage «moses» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 5).take 10 = ["כל", "הכלים", "שעשה", "משה", "משיחתן", "מקדשתן", "מכאן", "ואילך", "עבודתן", "מחנכתן"]) ∧
    (consecrated true a u = a ∧ consecrated false a u = u) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases u <;> decide

theorem consequence (a b : Bool) :
    (inPassage «moses» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 33).take 8 = ["חד", "אמר", "של", "כלאים", "וחד", "אמר", "של", "בוץ"]) ∧
    (beltDispute a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ServiceInauguratesHim

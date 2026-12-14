import VerifiedTalmud.Catalog
/-! 94b:11. Each flag says that the act is a normal instance of the labor it is assigned to. The Rabbis challenge each comparison before Rabbi Abahu. Any single failure is enough in this model. -/
namespace Talmud.BraidingPaintingParting
open Catalog

def words : List String := ["וכן", "הגודלת", "כו':", "גודלת", "כוחלת", "ופוקסת", "משום", "מאי", "מחייבא", "אמר", "רבי", "אבין", "א\"ר", "יוסי", "בר'", "חנינא", "גודלת", "משום", "אורגת", "כוחלת", "משום", "כותבת", "פוקסת", "משום", "טווה", "אמרו", "רבנן", "קמיה", "דרבי", "אבהו", "וכי", "דרך", "אריגה", "בכך", "וכי", "דרך", "כתיבה", "בכך", "וכי", "דרך", "טויה", "בכך", "אלא", "א\"ר", "אבהו", "לדידי", "מפרשא", "לי", "מיניה", "דר'", "יוסי", "בר'", "חנינא"]

abbrev allFit (weave write spin : Bool) := weave && write && spin

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 13).take 3 = ["יוסי", "בר'", "חנינא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 29).take 1 = ["אבהו"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 16).take 9 = ["גודלת", "משום", "אורגת", "כוחלת", "משום", "כותבת", "פוקסת", "משום", "טווה"]) ∧
    (allFit a b c = true ↔ a = true ∧ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (a b c : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 30).take 12 = ["וכי", "דרך", "אריגה", "בכך", "וכי", "דרך", "כתיבה", "בכך", "וכי", "דרך", "טויה", "בכך"]) ∧
    (allFit a b false = false ∧ allFit a false c = false ∧ allFit false b c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.BraidingPaintingParting

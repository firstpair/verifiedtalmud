import VerifiedTalmud.Catalog
/-! 112a:3. The previous account compares the fruit to a pot. In the following year the fruit fits in one hand. These are narrative comparisons without a volume conversion. The citation interprets the decline through the contrast of fruitful land and salt waste. -/
namespace Talmud.ThePeachInElazarsHand
open Catalog

def words : List String := ["לשנה", "איקלע", "ר'", "אלעזר", "להתם", "ואייתו", "לקמיה", "נקטו", "בידיה", "ואמר", "(תהלים", "קז,", "לד)", "ארץ", "פרי", "למלחה", "מרעת", "יושבי", "בה"]

abbrev contrast431 (later : Bool) := if later then ("hand","salt waste") else ("pot","fruitful land")

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 2 = ["ר'", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 5 = ["לשנה", "איקלע", "ר'", "אלעזר", "להתם"] ∧
     (words.drop 7).take 2 = ["נקטו", "בידיה"]) ∧
    ((contrast431 false).1 = "pot" ∧ (contrast431 true).1 = "hand") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 13).take 6 = ["ארץ", "פרי", "למלחה", "מרעת", "יושבי", "בה"]) ∧
    ((contrast431 l).2 = "salt waste" ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ThePeachInElazarsHand

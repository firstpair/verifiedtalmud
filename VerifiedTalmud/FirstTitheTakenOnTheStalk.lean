import VerifiedTalmud.Catalog
/-! 35b:5. Identify the precise case introduced in the answer citing Rabbi Abbahu. No general validity test is assumed. With the timing fixed, distinguish the two priestly portions in this example. -/
namespace Talmud.FirstTitheTakenOnTheStalk
open Catalog

def words : List String := ["לא", "צריכא", "שהקדימו", "בשיבלים", "ונטלה", "הימנו", "תרומת", "מעשר", "ולא", "נטלה", "הימנו", "תרומה", "גדולה", "וכדרבי", "אבהו"]

abbrev caseFits (early titheRemoved greatRemoved : Bool) := early && titheRemoved && !greatRemoved

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 13).take 2 = ["וכדרבי", "אבהו"]) else
  false

theorem textualCase (t g : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 2).take 2 = ["שהקדימו", "בשיבלים"]) ∧
    (caseFits false t g = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases g <;> decide

theorem consequence (t g : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 4).take 9 = ["ונטלה", "הימנו", "תרומת", "מעשר", "ולא", "נטלה", "הימנו", "תרומה", "גדולה"]) ∧
    (caseFits true t g = true ↔ t = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases g <;> decide

end Talmud.FirstTitheTakenOnTheStalk

import VerifiedTalmud.Catalog
/-! 135b:1–2. The first flag says one gift has only monetary sanctity, the second that the other has bodily sanctity. The verse separates them because the kinds differ. When the sanctity is the same there is nothing to separate, so the Torah would have written neither the conjunction nor “first”. Rabbi Il’ai is taken to be the Tanna Rabbi Il’ai (i). -/
namespace Talmud.MonetaryAndBodilySanctity
open Catalog

def paragraph1 : List String := ["ורבנן", "לא", "נכתוב", "רחמנא", "לא", "וי\"ו", "ולא", "ראשית"]
def paragraph2 : List String := ["ורבי", "אלעאי", "איידי", "דהאי", "קדושת", "דמים", "והאי", "קדושת", "הגוף", "פסיק", "להו", "והדר", "ערבי", "להו"]

def words : List String := paragraph1 ++ paragraph2
abbrev needsSeparation (monetary bodily : Bool) : Bool := monetary != bodily

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilai-(i)» then decide ((words.drop 8).take 2 = ["ורבי", "אלעאי"]) else
  false

theorem textualCase (m b : Bool) :
    (inPassage «rabbi-ilai-(i)» = true ∧
     (words.drop 10).take 7 = ["איידי", "דהאי", "קדושת", "דמים", "והאי", "קדושת", "הגוף"]) ∧
    (needsSeparation true true = false ∧ (needsSeparation m b = true ↔ m ≠ b)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-ilai-(i)» = true ∧
     (words.drop 1).take 7 = ["לא", "נכתוב", "רחמנא", "לא", "וי\"ו", "ולא", "ראשית"]) ∧
    (needsSeparation m m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MonetaryAndBodilySanctity

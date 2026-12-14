import VerifiedTalmud.Catalog
/-! 36b:22–23. A true flag means Rav withdrew the ruling. He replies that Rav would have told him directly. The model requires both the claim and such direct word. -/
namespace Talmud.SheilaFollowsRav
open Catalog

def paragraph22 : List String := ["שילא", "בר", "אבינא", "עבד", "עובדא", "כוותיה", "דרב", "כי", "קא", "נח", "נפשיה", "דרב", "א\"ל", "לרב", "אסי", "זיל", "צנעיה", "ואי", "לא", "ציית", "גרייה", "הוא", "סבר", "גדייה", "א\"ל"]
def paragraph23 : List String := ["בתר", "דנח", "נפשיה", "דרב", "א\"ל", "הדר", "בך", "דהדר", "ביה", "רב", "א\"ל", "אם", "איתא", "דהדר", "ביה", "לדידי", "הוה", "אמר", "לי", "לא", "ציית", "גדייה", "א\"ל", "ולא", "מסתפי", "מר", "מדליקתא"]

def words : List String := paragraph22 ++ paragraph23
abbrev follows (retracted : Bool) := !retracted
abbrev accepted (claimed heardDirectly : Bool) := claimed && heardDirectly

def inPassage (p : Person) : Bool :=
  if p = «sheila-b-avina» then decide ((words.drop 0).take 3 = ["שילא", "בר", "אבינא"]) else
  if p = «rav» then decide ((words.drop 5).take 2 = ["כוותיה", "דרב"]) else
  if p = «rav-assi» then decide ((words.drop 13).take 2 = ["לרב", "אסי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «sheila-b-avina» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 3).take 4 = ["עבד", "עובדא", "כוותיה", "דרב"]) ∧
    (follows r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c h : Bool) :
    (inPassage «sheila-b-avina» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 36).take 8 = ["אם", "איתא", "דהדר", "ביה", "לדידי", "הוה", "אמר", "לי"]) ∧
    (accepted c h = false ↔ c = false ∨ h = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> decide

end Talmud.SheilaFollowsRav

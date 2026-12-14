import VerifiedTalmud.Catalog
/-! 80a:19–20. The first flag selects Rav Huna’s view, the second that the public offered the Pesaḥ in impurity. Rav Huna denies redress then; Rav Adda bar Ahava allows it. He holds that impurity is only overridden for the public, so the case of an impure offering yields no redress; only his view denies it. -/
namespace Talmud.RedressForAnImpurePesach
open Catalog

def paragraph19 : List String := ["רב", "הונא", "אמר", "אין", "תשלומין", "לפסח", "הבא", "בטומאה", "ורב", "אדא", "בר", "אהבה", "אמר", "יש", "תשלומין", "לפסח", "הבא", "בטומאה"]
def paragraph20 : List String := ["נימא", "בהא", "קמיפלגי", "דמאן", "דאמר", "אין", "תשלומין", "לפסח", "הבא", "בטומאה", "קסבר", "טומאה", "דחויה", "היא", "בציבור"]

def words : List String := paragraph19 ++ paragraph20
abbrev redress (hunaView broughtImpure : Bool) : Bool := !(hunaView && broughtImpure)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 4 = ["רב", "הונא", "אמר", "אין"]) else
  if p = «rav-adda-b-ahavah-(i)» then decide ((words.drop 8).take 4 = ["ורב", "אדא", "בר", "אהבה"]) else
  false

theorem textualCase (h b : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-adda-b-ahavah-(i)» = true ∧
     (words.drop 3).take 5 = ["אין", "תשלומין", "לפסח", "הבא", "בטומאה"]) ∧
    (redress true true = false ∧ redress false b = true ∧ redress h false = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases b <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-adda-b-ahavah-(i)» = true ∧
     (words.drop 29).take 4 = ["טומאה", "דחויה", "היא", "בציבור"]) ∧
    (redress h true = false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.RedressForAnImpurePesach

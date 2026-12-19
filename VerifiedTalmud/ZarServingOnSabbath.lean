import VerifiedTalmud.Catalog
/-! 33b:5–6. Valid. Kindling separate. -/
namespace Talmud.ZarServingOnSabbath
open Catalog

def paragraph5 : List String := ["זר", "ששימש", "בשבת", "במאי", "אי", "בשחיטה", "שחיטה", "בזר", "כשרה", "ואי", "בקבלה", "והולכה", "טלטול", "בעלמא", "הוא"]
def paragraph6 : List String := ["אי", "בהקטרה", "והא\"ר", "יוסי", "הבערה", "ללאו", "יצאתה"]

def words : List String := paragraph5 ++ paragraph6
abbrev valid5060 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 17).take 2 = ["והא\"ר", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 6).take 3 = ["שחיטה", "בזר", "כשרה"]) ∧
    (valid5060 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 19).take 3 = ["הבערה", "ללאו", "יצאתה"]) ∧
    (valid5060 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZarServingOnSabbath

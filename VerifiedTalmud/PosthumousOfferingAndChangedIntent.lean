import VerifiedTalmud.Catalog
/-! 7b:4. For the posthumous offering Rava distinguishes a change of sacrificial designation from a change of owner. Only the former triggers invalidity here. With the owner deceased, toggling the owner designation leaves the result fixed while toggling the sacrificial kind changes it. -/
namespace Talmud.PosthumousOfferingAndChangedIntent
open Catalog

def words : List String := ["ואמר", "רבא", "עולה", "הבאה", "לאחר", "מיתה", "שחטה", "בשינוי", "קודש", "פסולה", "בשינוי", "בעלים", "כשרה", "דאין", "בעלים", "לאחר", "מיתה"]

def invalid (changedKind _changedOwner : Bool) := changedKind

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (k o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 11 = ["עולה", "הבאה", "לאחר", "מיתה", "שחטה", "בשינוי", "קודש", "פסולה", "בשינוי", "בעלים", "כשרה"] ∧
     (words.drop 13).take 4 = ["דאין", "בעלים", "לאחר", "מיתה"]) ∧
    (invalid k o = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases o <;> decide

theorem consequence (k o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 10 = ["בשינוי", "קודש", "פסולה", "בשינוי", "בעלים", "כשרה", "דאין", "בעלים", "לאחר", "מיתה"]) ∧
    (invalid k true = invalid k false ∧ invalid true o ≠ invalid false o) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases o <;> decide

end Talmud.PosthumousOfferingAndChangedIntent

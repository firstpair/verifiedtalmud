import VerifiedTalmud.Catalog
/-! 23b:8–9. The first flag marks the lifting rather than the carrying out of the ashes; the second selects Reish Lakish’s view, which extends the tannaitic dispute to the lifting. A service needs all four priestly garments, while the verse names only two for the ashes. -/
namespace Talmud.LiftingAshesAsTempleService
open Catalog

def paragraph8 : List String := ["אמר", "ריש", "לקיש", "כמחלוקת", "בהוצאה", "כך", "מחלוקת", "בהרמה", "ורבי", "יוחנן", "אמר", "מחלוקת", "בהוצאה", "אבל", "בהרמה", "דברי", "הכל", "עבודה", "היא"]
def paragraph9 : List String := ["מאי", "טעמא", "דריש", "לקיש", "אמר", "לך", "אי", "ס\"ד", "עבודה", "היא", "יש", "לך", "עבודה", "שכשירה", "בשני", "כלים"]

def words : List String := paragraph8 ++ paragraph9
abbrev isService (lifting reishLakish : Bool) : Bool := lifting && !reishLakish
abbrev validWith (service : Bool) (garments : Nat) : Bool := !service || garments == 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 2).take 1 = ["לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 1 = ["יוחנן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 6 = ["אבל", "בהרמה", "דברי", "הכל", "עבודה", "היא"]) ∧
    (isService true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 29).take 6 = ["יש", "לך", "עבודה", "שכשירה", "בשני", "כלים"]) ∧
    (validWith (isService true r) 2 = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LiftingAshesAsTempleService

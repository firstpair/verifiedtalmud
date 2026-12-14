import VerifiedTalmud.Catalog
/-! 53b:1. The first flag marks an animal not yet born, the second a firstborn. One may blemish a firstborn only before it emerges. The first flag marks a blemish made before birth, the second a case that would otherwise need an exchange. Blemishing at the outset prevents the loss. -/
namespace Talmud.BlemishFirstbornBeforeEmerging
open Catalog

def words : List String := ["אפשר", "כדרב", "יהודה", "דאמר", "רב", "יהודה", "מותר", "לו", "לאדם", "להטיל", "מום", "בבכור", "קודם", "שיצא", "לאויר", "העולם", "הכא", "נמי", "אפשר", "דשדי", "ביה", "מומא", "מעיקרא"]

abbrev mayBlemish (beforeBirth firstborn : Bool) := beforeBirth || !firstborn
abbrev priestLoses (blemishedEarly exchangeNeeded : Bool) := exchangeNeeded && !blemishedEarly

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 4 = ["דאמר", "רב", "יהודה", "מותר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 6).take 10 = ["מותר", "לו", "לאדם", "להטיל", "מום", "בבכור", "קודם", "שיצא", "לאויר", "העולם"]) ∧
    (mayBlemish true f = true ∧ mayBlemish false true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 16).take 7 = ["הכא", "נמי", "אפשר", "דשדי", "ביה", "מומא", "מעיקרא"]) ∧
    (priestLoses true e = false ∧ priestLoses false true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.BlemishFirstbornBeforeEmerging

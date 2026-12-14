import VerifiedTalmud.Catalog
/-! 31b:8. The flag marks that the others fell because of him. Number the two images: blocking the road like a carcass, and lying like a blind man’s staff. -/
namespace Talmud.FirstCausedTheFall
open Catalog

def words : List String := ["אמר", "מר", "אם", "מחמת", "ראשון", "נפלו", "ראשון", "חייב", "בנזקי", "כולם", "מחמת", "ראשון", "היכי", "נפיל", "רב", "פפא", "אמר", "דפסקה", "לאורחיה", "כשלדא", "רב", "זביד", "אמר", "כחוטרא", "דסמיותא:"]

abbrev firstLiable (fellBecauseOfFirst : Bool) := fellBecauseOfFirst
abbrev image (p : Person) : Nat := if p = «rav-pappa» then 1 else if p = «rav-zevid» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 14).take 2 = ["רב", "פפא"]) else
  if p = «rav-zevid» then decide ((words.drop 20).take 2 = ["רב", "זביד"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 2).take 8 = ["אם", "מחמת", "ראשון", "נפלו", "ראשון", "חייב", "בנזקי", "כולם"]) ∧
    (firstLiable c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 14).take 3 = ["רב", "פפא", "אמר"] ∧
     (words.drop 20).take 3 = ["רב", "זביד", "אמר"]) ∧
    (image «rav-pappa» = 1 ∧ image «rav-zevid» = 2 ∧ image «rav-pappa» ≠ image «rav-zevid») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstCausedTheFall

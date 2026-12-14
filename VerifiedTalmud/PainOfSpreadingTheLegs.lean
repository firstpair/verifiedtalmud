import VerifiedTalmud.Catalog
/-! 39b:1. The first flag marks forced intercourse, the second pain that does not arise in willing intercourse. One forced is not like one willing, so the pain of the rape is compensable; willing intercourse brings no payment for pain. The flags are as above. The pain of spreading her legs on the ground, which belongs to the rape alone; pain she would also feel with her husband is not what is paid for. -/
namespace Talmud.PainOfSpreadingTheLegs
open Catalog

def words : List String := ["שסופה", "להצטער", "תחת", "בעלה", "אמרו", "לו", "אינו", "דומה", "נבעלת", "באונס", "לנבעלת", "ברצון", "אלא", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "צער", "של", "פיסוק", "הרגלים", "וכן", "הוא", "אומר", "(יחזקאל", "טז,", "כה)", "ותפשקי", "את", "רגליך", "לכל", "עובר"]

abbrev compensable (forced uniqueToRape : Bool) := forced && uniqueToRape

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 13).take 4 = ["אמר", "רב", "נחמן", "אמר"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 16).take 4 = ["אמר", "רבה", "בר", "אבוה"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 6).take 6 = ["אינו", "דומה", "נבעלת", "באונס", "לנבעלת", "ברצון"]) ∧
    (compensable true true = true ∧ compensable false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 20).take 4 = ["צער", "של", "פיסוק", "הרגלים"]) ∧
    (compensable true false = false ∧ compensable false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.PainOfSpreadingTheLegs

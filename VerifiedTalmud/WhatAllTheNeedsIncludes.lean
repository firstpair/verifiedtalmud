import VerifiedTalmud.Catalog
/-! 151b:3. The baraita explicates the inclusive wording about care of the deceased. Both cold and metal vessels are named for preventing swelling. Sealing to exclude air supplies the further case. The three entries exhaust the examples modeled here, without exhausting the mishna’s broader category. -/
namespace Talmud.WhatAllTheNeedsIncludes
open Catalog

def words : List String := ["כל", "לאתויי", "מאי", "לאתויי", "הא", "דת\"ר", "מביאין", "כלי", "מיקר", "וכלי", "מתכות", "ומניחין", "על", "כריסו", "כדי", "שלא", "תפוח", "ופוקקין", "את", "נקביו", "כדי", "שלא", "תיכנס", "בהן", "הרוח"]

inductive Care887 where | cold | metal | sealing deriving DecidableEq
open Care887
abbrev vessels887 (x : Care887) := x = cold ∨ x = metal
abbrev added887 (x : Care887) := vessels887 x ∨ x = sealing

theorem textualCase  :
    ((words.drop 0).take 3 = ["כל", "לאתויי", "מאי"] ∧
     (words.drop 6).take 11 = ["מביאין", "כלי", "מיקר", "וכלי", "מתכות", "ומניחין", "על", "כריסו", "כדי", "שלא", "תפוח"]) ∧
    (added887 cold ∧ added887 metal) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Care887) :
    ((words.drop 17).take 8 = ["ופוקקין", "את", "נקביו", "כדי", "שלא", "תיכנס", "בהן", "הרוח"]) ∧
    (added887 x ∧ ¬ vessels887 x ↔ x = sealing) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.WhatAllTheNeedsIncludes

import VerifiedTalmud.Catalog
/-! 28b:1. A prior perforation could coincide with the subsequent cut. Even an internal view needs the original site preserved to settle that question. Rabbah rules out external inspection of the gullet. Preserving the site cannot compensate for the missing internal view. -/
namespace Talmud.RabbahsTwoObstaclesToInspection
open Catalog

def words : List String := ["נשחטיה", "והדר", "נבדקיה", "דלמא", "במקום", "נקב", "קשחיט", "נבדקיה", "והדר", "נשחטיה", "האמר", "רבה", "וושט", "אין", "לו", "בדיקה", "מבחוץ", "אלא", "מבפנים"]

abbrev conclusive161 (inside intact : Bool) := inside && intact

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 11).take 1 = ["רבה"]) else
  false

theorem textualCase (intact : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 7 = ["נשחטיה", "והדר", "נבדקיה", "דלמא", "במקום", "נקב", "קשחיט"]) ∧
    (conclusive161 true intact = false ↔ intact = false) := by
  refine ⟨by decide, ?_⟩
  cases intact <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 7).take 3 = ["נבדקיה", "והדר", "נשחטיה"] ∧
     (words.drop 11).take 8 = ["רבה", "וושט", "אין", "לו", "בדיקה", "מבחוץ", "אלא", "מבפנים"]) ∧
    (conclusive161 false i = false ∧ conclusive161 true true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.RabbahsTwoObstaclesToInspection

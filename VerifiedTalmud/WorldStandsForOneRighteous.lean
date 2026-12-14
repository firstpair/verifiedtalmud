import VerifiedTalmud.Catalog
/-! 38b:14. Even for one: “the righteous is the foundation of the world”. The model counts the righteous and asks whether there is at least one. The flags mark the written form and the vocalized reading. It is written “His pious one”, singular, though read as plural. -/
namespace Talmud.WorldStandsForOneRighteous
open Catalog

def words : List String := ["(אמר)", "ר'", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "אפי'", "בשביל", "צדיק", "אחד", "העולם", "מתקיים", "שנאמר", "(משלי", "י,", "כה)", "וצדיק", "יסוד", "עולם", "ר'", "חייא", "דידיה", "אמר", "מהכא", "(שמואל", "א", "ב,", "ט)", "רגלי", "חסידיו", "ישמור", "חסידיו", "טובא", "משמע", "אמר", "רב", "נחמן", "בר", "יצחק", "חסידו", "כתיב"]

abbrev worldStands (righteous : Nat) : Bool := decide (1 ≤ righteous)
abbrev singular (writtenSingular readPlural : Bool) := writtenSingular && readPlural

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 2).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 36).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 8).take 5 = ["בשביל", "צדיק", "אחד", "העולם", "מתקיים"]) ∧
    (worldStands 1 = true ∧ worldStands 0 = false ∧ worldStands (n + 1) = true) := by
  refine ⟨by decide, ?_⟩
  simp [worldStands]

theorem consequence (r : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 40).take 2 = ["חסידו", "כתיב"]) ∧
    (singular true true = true ∧ singular false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WorldStandsForOneRighteous

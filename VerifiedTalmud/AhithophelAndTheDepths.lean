import VerifiedTalmud.Catalog
/-! 53b:1. The flags mark one who knows the answer and one who speaks. Only one who knows and keeps silent is cursed. Making peace for one couple already permits erasing the Name; peace for the whole world is at least that much, so it is permitted too. -/
namespace Talmud.AhithophelAndTheDepths
open Catalog

def words : List String := ["אחספא", "ונשדיה", "בתהומא", "ומנח", "ליכא", "דקאמר", "ליה", "מידי", "אמר", "דוד", "כל", "דידע", "למימר", "ואינו", "אומר", "יחנק", "בגרונו", "נשא", "אחיתופל", "ק\"ו", "בעצמו", "ומה", "לעשות", "שלום", "בין", "איש", "לאשתו", "אמרה", "תורה", "שמי", "שנכתב", "בקדושה", "ימחה", "על", "המים", "לעשות", "שלום", "לכל", "העולם", "כולו", "על", "אחת", "כמה", "וכמה", "אמר", "ליה", "שרי"]

abbrev cursed (knows speaks : Bool) := knows && !speaks
abbrev erasureAllowed (minScope scope : Nat) : Bool := decide (minScope ≤ scope)

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 8).take 2 = ["אמר", "דוד"]) else
  if p = «achitofel» then decide ((words.drop 17).take 2 = ["נשא", "אחיתופל"]) else
  false

theorem textualCase (k s : Bool) :
    (inPassage «king-david» = true ∧
     inPassage «achitofel» = true ∧
     (words.drop 10).take 7 = ["כל", "דידע", "למימר", "ואינו", "אומר", "יחנק", "בגרונו"]) ∧
    (cursed k s = true ↔ k = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

theorem consequence (world : Nat) :
    (inPassage «king-david» = true ∧
     inPassage «achitofel» = true ∧
     (words.drop 22).take 13 = ["לעשות", "שלום", "בין", "איש", "לאשתו", "אמרה", "תורה", "שמי", "שנכתב", "בקדושה", "ימחה", "על", "המים"]) ∧
    (1 ≤ world → erasureAllowed 1 world = true) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact decide_eq_true h

end Talmud.AhithophelAndTheDepths

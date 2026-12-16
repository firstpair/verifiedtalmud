import VerifiedTalmud.Catalog
/-! 29b:1. The theft term is followed by a specification of armed robbery. It supplies the extraordinary case for this interpretation. The loss heading is followed by the sinking of the ship at sea. The two terms introduce distinct examples. -/
namespace Talmud.RabbahsGlossesOnTheftAndLoss
open Catalog

def words : List String := ["כדרבה", "דאמר", "רבה", "נגנבו", "בלסטים", "מזויין", "אבדו", "שטבעה", "ספינתו", "בים"]

abbrev theft152 := (words.drop 3).take 3
abbrev loss152 := words.drop 6

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 2 = ["דאמר", "רבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 3 = ["כדרבה", "דאמר", "רבה"] ∧
     (words.drop 3).take 3 = ["נגנבו", "בלסטים", "מזויין"]) ∧
    (theft152.head? = some "נגנבו" ∧ theft152.drop 1 = ["בלסטים","מזויין"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 6).take 4 = ["אבדו", "שטבעה", "ספינתו", "בים"]) ∧
    (loss152.head? ≠ theft152.head? ∧ loss152.drop 1 = ["שטבעה","ספינתו","בים"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbahsGlossesOnTheftAndLoss

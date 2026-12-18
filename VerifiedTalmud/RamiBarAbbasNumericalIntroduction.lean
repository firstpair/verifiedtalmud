import VerifiedTalmud.Catalog
import VerifiedTalmud.Patriarchs
/-! 32a:19. Follow the Hebrew and aligned attribution on 32a:19. Extend the earlier letter table for the spelling at 32b:1, using ordinary values for final letters. Use the aligned explanation’s schematic 365-day year for the saying on 32b:1. The arithmetic establishes the number of exceptions alone. -/
namespace Talmud.RamiBarAbbasNumericalIntroduction
open Catalog

def words : List String := ["ואמר", "רמי", "בר", "אבא"]

def value1690 (c : Char) : Option Nat := if c = 'ש' then some 300 else if c = 'ט' then some 9 else if c = 'ן' then some 50 else Talmud.Patriarchs.letter c
abbrev number1690 (s : String) := (s.toList.mapM value1690).map List.sum

def inPassage (p : Person) : Bool :=
  if p = «rami-b-abba» then decide ((words.drop 1).take 3 = ["רמי", "בר", "אבא"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-abba» = true ∧
     (words.drop 0).take 4 = ["ואמר", "רמי", "בר", "אבא"]) ∧
    (number1690 "השטן" = some 364 ∧ number1690 "שטן" = some 359) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rami-b-abba» = true ∧
     (words.drop 0).take 4 = ["ואמר", "רמי", "בר", "אבא"]) ∧
    (364 + n = 365 ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RamiBarAbbasNumericalIntroduction

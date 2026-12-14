import VerifiedTalmud.Catalog
/-! 66b:13–14. One for each class of act: sacrifice and incense, embracing and kissing, and inward joy. The paragraph does not say which of Rav and Levi held which opinion. Death 1 is the sword, 2 the plague and 3 dropsy. Witnesses with warning give the first, witnesses alone the second, and neither the third. -/
namespace Talmud.ThreeDeathsAfterTheCalf
open Catalog

def paragraph13 : List String := ["איתמר", "רב", "ולוי", "חד", "אמר", "זיבח", "וקיטר", "בסייף", "גפף", "ונישק", "במיתה", "שמח", "בלבבו", "בהדרוקן"]
def paragraph14 : List String := ["וחד", "אמר", "עדים", "והתראה", "בסייף", "עדים", "בלא", "התראה", "במיתה", "לא", "עדים", "ולא", "התראה", "בהדרוקן"]

def words : List String := paragraph13 ++ paragraph14
abbrev death (witnesses warning : Bool) : Nat := if witnesses && warning then 1 else if witnesses then 2 else 3

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["איתמר", "רב"]) else
  if p = «levi-b-sisi» then decide ((words.drop 2).take 2 = ["ולוי", "חד"]) else
  false

theorem textualCase (s p d : Nat) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 5).take 9 = ["זיבח", "וקיטר", "בסייף", "גפף", "ונישק", "במיתה", "שמח", "בלבבו", "בהדרוקן"]) ∧
    (s = 1 → p = 1 → d = 1 → s + p + d = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 16).take 12 = ["עדים", "והתראה", "בסייף", "עדים", "בלא", "התראה", "במיתה", "לא", "עדים", "ולא", "התראה", "בהדרוקן"]) ∧
    (death true true = 1 ∧ death true false = 2 ∧ death false w = 3) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ThreeDeathsAfterTheCalf

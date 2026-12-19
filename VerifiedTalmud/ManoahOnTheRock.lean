import VerifiedTalmud.Catalog
/-! 119b:3–4. Ark rest. Offered on rock. -/
namespace Talmud.ManoahOnTheRock
open Catalog

def paragraph3 : List String := ["אלא", "למ\"ד", "זו", "וזו", "ירושלים", "בשלמא", "נחלה", "נחלת", "עולמים", "אלא", "מנוחה", "מאי", "מנוחה", "מנוחת", "ארון", "דכתיב", "ויהי", "כנוח", "הארון"]
def paragraph4 : List String := ["בשלמא", "למ\"ד", "זו", "וזו", "ירושלים", "אבל", "שילה", "הוה", "שריא", "במות", "היינו", "דכתיב", "(שופטים", "יג,", "יט)", "ויקח", "מנוח", "את", "גדי", "העזים", "ואת", "המנחה", "ויעל", "על", "הצור", "לה'"]

def words : List String := paragraph3 ++ paragraph4
abbrev bamot5036 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «manoah» then decide ((words.drop 35).take 1 = ["מנוח"]) else
  false

theorem textualCase  :
    (inPassage «manoah» = true ∧
     (words.drop 11).take 4 = ["מאי", "מנוחה", "מנוחת", "ארון"]) ∧
    (bamot5036 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «manoah» = true ∧
     (words.drop 34).take 5 = ["ויקח", "מנוח", "את", "גדי", "העזים"]) ∧
    (bamot5036 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ManoahOnTheRock

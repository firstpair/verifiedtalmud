import VerifiedTalmud.Catalog
/-! 54b:9. Phrases: 0 Ephrath, 1 field of the wood. Benjamin, the ravenous wolf. -/
namespace Talmud.EphrathAndTheFieldOfTheWood
open Catalog

def words : List String := ["הנה", "שמענוה", "באפרתה", "מצאנוה", "בשדה", "יער", "באפרתה", "זה", "יהושע", "דקאתי", "מאפרים", "מצאנוה", "בשדה", "יער", "זה", "בנימין", "דכתיב", "(בראשית", "מט,", "כז)", "בנימין", "זאב", "יטרף:"]

abbrev allusion2708 (phrase : Nat) : String := if phrase == 0 then "Joshua" else "Benjamin"

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 7).take 2 = ["זה", "יהושע"]) else
  if p = «benjamin» then decide ((words.drop 14).take 2 = ["זה", "בנימין"]) else
  false

theorem textualCase  :
    (inPassage «joshua» = true ∧
     inPassage «benjamin» = true ∧
     (words.drop 6).take 5 = ["באפרתה", "זה", "יהושע", "דקאתי", "מאפרים"]) ∧
    (allusion2708 0 = "Joshua") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «joshua» = true ∧
     inPassage «benjamin» = true ∧
     (words.drop 11).take 5 = ["מצאנוה", "בשדה", "יער", "זה", "בנימין"]) ∧
    (allusion2708 1 = "Benjamin") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EphrathAndTheFieldOfTheWood

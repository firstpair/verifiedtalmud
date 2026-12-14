import VerifiedTalmud.Catalog
/-! 88a:15. Number generations consecutively, with children one step and grandchildren two steps below. Use the standard values of the seven letters. The Talmud applies this reckoning to the word nearby. Rav Huna’s paragraph only cites the verse. -/
namespace Talmud.GrandchildrenAndLongDwelling
open Catalog

def words : List String := ["אמר", "רב", "הונא", "מאי", "קראה", "(דברים", "ד,", "כה)", "כי", "תוליד", "בנים", "ובני", "בנים", "ונושנתם"]

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 1 = ["הונא"]) else
  false

theorem textualCase (g c n : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 8).take 5 = ["כי", "תוליד", "בנים", "ובני", "בנים"]) ∧
    (c = g + 1 → n = c + 1 → n = g + 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (v n s t m : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 13).take 1 = ["ונושנתם"]) ∧
    (v = 6 → n = 50 → s = 300 → t = 400 → m = 40 → v + n + v + s + n + t + m = 852) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GrandchildrenAndLongDwelling

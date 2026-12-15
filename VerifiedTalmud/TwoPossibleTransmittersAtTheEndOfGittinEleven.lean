import VerifiedTalmud.Catalog
/-! 11b:15. Read the alternate formula as preserving two candidate speakers for one statement. Do not resolve the attribution or supply the continuation. -/
namespace Talmud.TwoPossibleTransmittersAtTheEndOfGittinEleven
open Catalog

def words : List String := ["אמר", "אמימר", "ואיתימא", "רב", "פפא"]

abbrev reports := [«amemar»,«rav-pappa»]
abbrev sourceOf (alternate : Bool) := if alternate then «rav-pappa» else «amemar»

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 1).take 1 = ["אמימר"]) else
  if p = «rav-pappa» then decide ((words.drop 3).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «amemar» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 5 = ["אמר", "אמימר", "ואיתימא", "רב", "פפא"]) ∧
    (reports.Nodup ∧ reports.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 1).take 4 = ["אמימר", "ואיתימא", "רב", "פפא"]) ∧
    (sourceOf a ∈ reports ∧ sourceOf a ≠ sourceOf (!a)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoPossibleTransmittersAtTheEndOfGittinEleven

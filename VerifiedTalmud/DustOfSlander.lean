import VerifiedTalmud.Catalog
/-! 165a:1–2. The first flag reads the statement as full slander, the second as its dust. Take a population p. Most fail in robbery, a minority in forbidden relations, and all in the dust of slander. -/
namespace Talmud.DustOfSlander
open Catalog

def paragraph1 : List String := ["אלא", "אבק", "לשון", "הרע"]
def paragraph2 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "רוב", "בגזל", "ומיעוט", "בעריות", "והכל", "בלשון", "הרע", "בלשון", "הרע", "סלקא", "דעתך", "אלא", "אבק", "לשון", "הרע:"]

def words : List String := paragraph1 ++ paragraph2
abbrev allFail (fullSlander dustOnly : Bool) := !fullSlander && dustOnly

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 5 = ["אמר", "רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 7).take 3 = ["אמר", "רב", "רוב"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 4 = ["אלא", "אבק", "לשון", "הרע"]) ∧
    (allFail f true = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (p g a s : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 7 = ["רוב", "בגזל", "ומיעוט", "בעריות", "והכל", "בלשון", "הרע"]) ∧
    (2 * g > p → 2 * a < p → g ≤ p → s = p → a < g ∧ a < s) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DustOfSlander

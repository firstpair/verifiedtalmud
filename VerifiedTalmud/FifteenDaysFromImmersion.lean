import VerifiedTalmud.Catalog
/-! 39b:1. She immerses at the end of the seven days counted from the sighting, so fifteen days after immersion are twenty-two after the sighting. Seven days of niddah and eleven days of ziva make an eighteen-day cycle; the twenty-second day falls four days past it, which fits the gloss that she is then in her days of niddah. -/
namespace Talmud.FifteenDaysFromImmersion
open Catalog

def words : List String := ["ואמר", "רב", "יהודה", "אמר", "שמואל", "ל\"ש", "אלא", "ט\"ו", "לטבילתה", "שהן", "כ\"ב", "לראייתה"]

abbrev niddahAndZiva : Nat := 7 + 11

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 4 = ["רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (i s : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 5 = ["ט\"ו", "לטבילתה", "שהן", "כ\"ב", "לראייתה"]) ∧
    (i = 15 → s = 7 → i + s = 22) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 3 = ["שהן", "כ\"ב", "לראייתה"]) ∧
    (d = 22 → niddahAndZiva < d ∧ d - niddahAndZiva = 4) := by
  refine ⟨by decide, ?_⟩
  unfold niddahAndZiva
  omega

end Talmud.FifteenDaysFromImmersion

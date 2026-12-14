import VerifiedTalmud.Catalog
/-! 11b:1. Reading 1 is a soft mouth, enticement; reading 2 is crushing labour. Rabbi Elazar, disputing with Rabbi Shmuel bar Naḥmani, is taken as the amora ben Pedat. He reads it as crushing, so the bondage was harsh from the start. -/
namespace Talmud.SoftMouthOrCrushing
open Catalog

def words : List String := ["בפרך", "רבי", "אלעזר", "אמר", "בפה", "רך", "רבי", "שמואל", "בר", "נחמני", "אמר", "בפריכה"]

abbrev reading (sage : Person) : Nat := if sage = «rabbi-elazar-b-pedat» then 1 else if sage = «rabbi-shmuel-b-nahmani» then 2 else 0
abbrev harshFromStart (r : Nat) : Bool := r == 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 1 = ["אלעזר"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 7).take 3 = ["שמואל", "בר", "נחמני"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 1).take 5 = ["רבי", "אלעזר", "אמר", "בפה", "רך"]) ∧
    (reading «rabbi-elazar-b-pedat» = 1 ∧ harshFromStart (reading «rabbi-elazar-b-pedat») = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 6).take 6 = ["רבי", "שמואל", "בר", "נחמני", "אמר", "בפריכה"]) ∧
    (reading «rabbi-shmuel-b-nahmani» = 2 ∧ harshFromStart (reading «rabbi-shmuel-b-nahmani») = true ∧ reading «rabbi-elazar-b-pedat» ≠ reading «rabbi-shmuel-b-nahmani») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SoftMouthOrCrushing

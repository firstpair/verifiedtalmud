import VerifiedTalmud.Catalog
/-! 10a:2. The first flag marks a professional craftsman, the second stitches that are only temporary (makhliv). A layman sews normally; a craftsman only with temporary stitches. Readings: 1 skipping stitches in the middle (Rabbi Yoḥanan), 2 uneven stitches like a dog’s teeth (Rabba bar Shmuel), 0 no reading given. -/
namespace Talmud.LooseStitchesOnTheFestival
open Catalog

def words : List String := ["והאומן", "מכליב:", "מאי", "מכליב", "רבי", "יוחנן", "אמר", "מפסיע", "רבה", "בר", "שמואל", "אמר", "שיני", "כלבתא:"]

abbrev mayStitch (craftsman temporary : Bool) : Bool := !craftsman || temporary
abbrev stitchOf (p : Person) : Nat := if p = «rabbi-yochanan-b-napacha» then 1 else if p = «rabbah-bar-shmuel» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 4 = ["רבי", "יוחנן", "אמר", "מפסיע"]) else
  if p = «rabbah-bar-shmuel» then decide ((words.drop 8).take 5 = ["רבה", "בר", "שמואל", "אמר", "שיני"]) else
  false

theorem textualCase (c t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-bar-shmuel» = true ∧
     (words.drop 0).take 2 = ["והאומן", "מכליב:"]) ∧
    (mayStitch c t = true ↔ (c = false ∨ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-bar-shmuel» = true ∧
     (words.drop 2).take 6 = ["מאי", "מכליב", "רבי", "יוחנן", "אמר", "מפסיע"]) ∧
    (stitchOf «rabbi-yochanan-b-napacha» = 1 ∧ stitchOf «rabbah-bar-shmuel» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LooseStitchesOnTheFestival

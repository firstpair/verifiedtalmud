import VerifiedTalmud.Catalog
/-! 35b:8. Represent Gibeah of Benjamin as a place cue, deferring any personal attribution for that phrase. The second cue names Naboth as the object of the curse. The line is a mnemonic for later discussions. The names here are subjects, not a chain of speakers. -/
namespace Talmud.TheMnemonicForSacredNames
open Catalog

def words : List String := ["(אברהם", "דלטיא", "לנבות", "בגבעת", "בנימן", "שלמה", "דניאל", "סימן)"]

abbrev cues1232 := [some «abraham»,some «navot»,none,some «king-solomon»,some «daniel»]
abbrev people1232 := cues1232.filterMap id

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 0).take 1 = ["(אברהם"]) else
  if p = «navot» then decide ((words.drop 2).take 1 = ["לנבות"]) else
  if p = «king-solomon» then decide ((words.drop 5).take 1 = ["שלמה"]) else
  if p = «daniel» then decide ((words.drop 6).take 1 = ["דניאל"]) else
  false

theorem textualCase  :
    (inPassage «abraham» = true ∧
     inPassage «navot» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «daniel» = true ∧
     (words.drop 0).take 8 = ["(אברהם", "דלטיא", "לנבות", "בגבעת", "בנימן", "שלמה", "דניאל", "סימן)"]) ∧
    (cues1232.length = 5 ∧ cues1232[2]? = some none ∧ cues1232[1]? = some (some «navot»)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abraham» = true ∧
     inPassage «navot» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «daniel» = true ∧
     (words.drop 3).take 5 = ["בגבעת", "בנימן", "שלמה", "דניאל", "סימן)"]) ∧
    (people1232 = [«abraham»,«navot»,«king-solomon»,«daniel»] ∧ people1232.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheMnemonicForSacredNames

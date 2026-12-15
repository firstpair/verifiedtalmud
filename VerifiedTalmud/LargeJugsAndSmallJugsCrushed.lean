import VerifiedTalmud.Catalog
/-! 16a:18. The mishna says an animal is not forewarned for lying down, yet a baraita says it is forewarned for crushing people, animals and vessels. The first flag is the mishna’s rule; the second the baraita’s. One source speaks of large jugs, the other of small ones. Plain Rabbi Elazar speaking in the Gemara is taken to be the Amora Rabbi Elazar ben Pedat. The flag is that the jugs are large; the first value is the large case. -/
namespace Talmud.LargeJugsAndSmallJugsCrushed
open Catalog

def words : List String := ["איכא", "דרמי", "לה", "מירמא", "תנן", "ולא", "לרבוץ", "והתניא", "ולמעך", "את", "האדם", "ואת", "הבהמה", "ואת", "הכלים", "אמר", "רבי", "אלעזר", "לא", "קשיא", "כאן", "בפכין", "גדולים", "כאן", "בפכין", "קטנים"]

abbrev forewarnedForLying (largeJugs : Bool) : Bool := !largeJugs
abbrev contradiction (notForLying crushLying : Bool) : Bool := notForLying && crushLying

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 15).take 3 = ["אמר", "רבי", "אלעזר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 4).take 7 = ["תנן", "ולא", "לרבוץ", "והתניא", "ולמעך", "את", "האדם"]) ∧
    (contradiction true true = true ∧ contradiction m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 20).take 6 = ["כאן", "בפכין", "גדולים", "כאן", "בפכין", "קטנים"]) ∧
    (forewarnedForLying true = false ∧ forewarnedForLying false = true ∧ contradiction (forewarnedForLying true) c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.LargeJugsAndSmallJugsCrushed

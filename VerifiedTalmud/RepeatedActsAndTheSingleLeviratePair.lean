import VerifiedTalmud.Catalog
/-! 52a:1. Distinguish repeated bills and repeated declarations from the mixed sequence in the example. Track the outstanding halitza in this case alone. Release denotes completion of halitza. -/
namespace Talmud.RepeatedActsAndTheSingleLeviratePair
open Catalog

def words : List String := ["האי", "גט", "אחר", "גט", "הוא", "אמר", "רב", "יהודה", "הכי", "קאמר", "גט", "אחר", "הגט", "ומאמר", "אחר", "מאמר", "כדאמרן", "יבם", "אחד", "ויבמה", "אחת", "כיצד", "התרתן", "עשה", "מאמר", "ביבמתו", "ונתן", "לה", "גט", "צריכה", "הימנו", "חליצה:"]

inductive Step where | declaration | bill | release deriving DecidableEq
open Step
abbrev repeats (a b : Step) := a == b
abbrev pending (steps : List Step) := release ∉ steps

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 17 = ["האי", "גט", "אחר", "גט", "הוא", "אמר", "רב", "יהודה", "הכי", "קאמר", "גט", "אחר", "הגט", "ומאמר", "אחר", "מאמר", "כדאמרן"]) ∧
    (repeats bill bill = true ∧ repeats declaration declaration = true ∧ repeats declaration bill = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 17).take 15 = ["יבם", "אחד", "ויבמה", "אחת", "כיצד", "התרתן", "עשה", "מאמר", "ביבמתו", "ונתן", "לה", "גט", "צריכה", "הימנו", "חליצה:"]) ∧
    (pending [declaration,bill] ∧ ¬ pending [declaration,bill,release]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RepeatedActsAndTheSingleLeviratePair

import VerifiedTalmud.Catalog
/-! 25b:14. The first flag marks a sin for which one brings an offering, the second an intentional transgression. Like transgressions, which bring no offering, unwitting sins that bring none are atoned for. Sins that bring an offering are not atoned for by the goat. The Rabbi Yosei who transmits Reish Lakish’s statement is not identified here. -/
namespace Talmud.GoatAtonesForUnsacrificedSins
open Catalog

def words : List String := ["איתמר", "נמי", "כי", "אתא", "רבין", "אמר", "ר'", "יוסי", "אמר", "ריש", "לקיש", "והתודה", "עליו", "את", "כל", "עונות", "בני", "ישראל", "ואת", "כל", "פשעיהם", "לכל", "חטאתם", "חטאים", "דומיא", "דפשעים", "מה", "פשעים", "דלאו", "בני", "קרבן", "מכפר", "אף", "חטאים", "דלאו", "בני", "קרבן", "מכפר", "אבל", "חטאים", "דבני", "קרבן", "לא", "מכפר"]

abbrev goatAtones (offeringLiable intentional : Bool) : Bool := intentional || !offeringLiable

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 2).take 3 = ["כי", "אתא", "רבין"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 9).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (l i : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 26).take 6 = ["מה", "פשעים", "דלאו", "בני", "קרבן", "מכפר"]) ∧
    (goatAtones l true = true ∧ goatAtones false i = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases i <;> decide

theorem consequence (l i : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 38).take 6 = ["אבל", "חטאים", "דבני", "קרבן", "לא", "מכפר"]) ∧
    (goatAtones true false = false ∧ (goatAtones l i = false ↔ l = true ∧ i = false)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases i <;> decide

end Talmud.GoatAtonesForUnsacrificedSins

import VerifiedTalmud.Catalog
/-! 25b:1. The intentional violation lacks karet, so even varying the second criterion cannot satisfy both necessary conditions. Under the objection invoking Rabbi Eliezer, voluntary presentation is another explanation even in the absence of a particular doubt. -/
namespace Talmud.TheUncertainCarcassAndTheVoluntaryOffering
open Catalog

def words : List String := ["אשם", "תלוי", "בא", "על", "הנבלה", "אמר", "ליה", "והאנן", "תנן", "וחכמים", "אומרים", "אינו", "מביא", "אשם", "תלוי", "אלא", "על", "דבר", "שזדונו", "כרת", "ושגגתו", "חטאת", "ואי", "ר'", "אליעזר", "בנדבה", "נמי", "אתי"]

abbrev eligible (karet sinOffering : Bool) := karet && sinOffering
abbrev possible (voluntary doubt : Bool) := voluntary || doubt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 23).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 5 = ["אשם", "תלוי", "בא", "על", "הנבלה"] ∧
     (words.drop 15).take 7 = ["אלא", "על", "דבר", "שזדונו", "כרת", "ושגגתו", "חטאת"]) ∧
    (eligible false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 22).take 6 = ["ואי", "ר'", "אליעזר", "בנדבה", "נמי", "אתי"]) ∧
    (possible v false = possible v true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TheUncertainCarcassAndTheVoluntaryOffering

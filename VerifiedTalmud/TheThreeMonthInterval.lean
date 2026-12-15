import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 69a:5–6. Count months from entry into the interval and take the duration premise as a hypothesis of the question. Split the total duration into elapsed and remaining months. Model the attempted inference without deciding the later debate. -/
namespace Talmud.TheThreeMonthInterval
open Catalog

def paragraph5 : List String := ["והא", "תנא", "דבי", "ר'", "ישמעאל", "בן", "ולא", "אב"]
def paragraph6 : List String := ["היכי", "דמי", "אילימא", "דאיעבר", "בתר", "דאייתי", "שתי", "שערות", "ואוליד", "מקמי", "דלקיף", "זקן", "מי", "איכא", "שהות", "כולי", "האי", "והא", "א\"ר", "כרוספדאי", "כל", "ימיו", "של", "בן", "סורר", "ומורה", "אינו", "אלא", "ג'", "חדשים", "בלבד", "אלא", "לאו", "דאיעבר", "מקמי", "דלייתי", "שתי", "שערות", "ואוליד", "מקמיה", "דלקיף", "זקן", "וש\"מ", "קטן", "מוליד"]

def words : List String := paragraph5 ++ paragraph6
abbrev withinWindow (m : Nat) : Prop := m < 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 4).take 1 = ["ישמעאל"]) else
  if p = «rabbi-kruspedai» then decide ((words.drop 27).take 1 = ["כרוספדאי"]) else
  false

theorem textualCase (duration start : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-kruspedai» = true ∧
     (words.drop 5).take 3 = ["בן", "ולא", "אב"] ∧
     (words.drop 28).take 11 = ["כל", "ימיו", "של", "בן", "סורר", "ומורה", "אינו", "אלא", "ג'", "חדשים", "בלבד"]) ∧
    (3 < duration → ¬ withinWindow (start + duration)) := by
  refine ⟨by decide, ?_⟩
  unfold withinWindow
  omega

theorem consequence (elapsed remaining : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-kruspedai» = true ∧
     (words.drop 20).take 5 = ["מי", "איכא", "שהות", "כולי", "האי"] ∧
     (words.drop 39).take 7 = ["אלא", "לאו", "דאיעבר", "מקמי", "דלייתי", "שתי", "שערות"]) ∧
    (withinWindow remaining → 3 < elapsed + remaining → 1 < elapsed) := by
  refine ⟨by decide, ?_⟩
  unfold withinWindow
  omega

end Talmud.TheThreeMonthInterval

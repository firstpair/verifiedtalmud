import VerifiedTalmud.Catalog
/-! 23b:9. The question about Jacob treats the exclusion of bad speech as given. In the proposed explanation, including ostensibly good speech as well requires that it too cause harm. Adding the premise about harmful favor changes the judgment exactly for the initially favorable category. -/
namespace Talmud.WarningAboutSpeakingToJacob
open Catalog

def words : List String := ["שנאמר", "(בראשית", "לא,", "כט)", "השמר", "לך", "מדבר", "עם", "יעקב", "מטוב", "ועד", "רע", "בשלמא", "רע", "שפיר", "אלא", "טוב", "אמאי", "לא", "אלא", "לאו", "ש\"מ", "טובתו", "רעה", "היא", "ש\"מ:"]

def excluded (ostensiblyGood harm : Bool) := !ostensiblyGood || harm

def inPassage (p : Person) : Bool :=
  if p = «jacob» then decide ((words.drop 8).take 1 = ["יעקב"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «jacob» = true ∧
     (words.drop 4).take 8 = ["השמר", "לך", "מדבר", "עם", "יעקב", "מטוב", "ועד", "רע"] ∧
     (words.drop 12).take 7 = ["בשלמא", "רע", "שפיר", "אלא", "טוב", "אמאי", "לא"]) ∧
    ((excluded false h = true ∧ excluded true h = true) ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (g : Bool) :
    (inPassage «jacob» = true ∧
     (words.drop 19).take 7 = ["אלא", "לאו", "ש\"מ", "טובתו", "רעה", "היא", "ש\"מ:"]) ∧
    (excluded g false ≠ excluded g true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.WarningAboutSpeakingToJacob

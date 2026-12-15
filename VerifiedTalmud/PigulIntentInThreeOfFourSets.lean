import VerifiedTalmud.Catalog
/-! 42a:7–8. The first flag marks a reading that needs the priest to be silent in one set, the second that the baraita mentions silence. Rava’s reading needs silence, and the baraita says nothing of it. The first flag marks the rule that one acts on one’s first intent, the second that the priest was silent in a set. He had improper intent in the first three sets and was silent in the fourth; if the first intent carries, the silent set is covered too, which is why repeating it each time needs explaining. -/
namespace Talmud.PigulIntentInThreeOfFourSets
open Catalog

def paragraph7 : List String := ["מה\"ד", "אי", "ס\"ד", "על", "דעת", "ראשונה", "הוא", "מיהדר", "פיגולי", "בשלישית", "למה", "לי", "קמ\"ל", "מתקיף", "לה", "רב", "אשי", "מידי", "שתק", "קתני"]
def paragraph8 : List String := ["אלא", "אמר", "רב", "אשי", "הכא", "במאי", "עסקינן", "כגון", "שפיגל", "בראשונה", "ובשניה", "ובשלישית", "מהו", "דתימא", "אי", "ס\"ד", "כל", "העושה", "על", "דעת", "ראשונה", "הוא", "עושה", "מהדר", "פיגולי", "בכל", "חדא", "וחדא", "למה", "לי", "קא", "משמע", "לן"]

def words : List String := paragraph7 ++ paragraph8
abbrev readingFits (needsSilence mentionsSilence : Bool) : Bool := !needsSilence || mentionsSilence
abbrev intentCarries (followsFirst silent : Bool) : Bool := followsFirst || !silent

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 13).take 4 = ["מתקיף", "לה", "רב", "אשי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 17).take 3 = ["מידי", "שתק", "קתני"]) ∧
    (readingFits true false = false ∧ readingFits false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 27).take 5 = ["כגון", "שפיגל", "בראשונה", "ובשניה", "ובשלישית"]) ∧
    (intentCarries true s = true ∧ intentCarries false s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PigulIntentInThreeOfFourSets

import VerifiedTalmud.Catalog
/-! 20b:17–19. The flags mark the view that thought is like speech and that the words were uttered. If thought were speech, he should simply say them aloud. The flags mark his impurity and the precedent of Sinai, where those impure were set apart. Both ground his contemplating without speaking. -/
namespace Talmud.ThoughtIsNotLikeSpeech
open Catalog

def paragraph17 : List String := ["גמ׳", "אמר", "רבינא", "זאת", "אומרת", "הרהור", "כדבור", "דמי", "דאי", "סלקא", "דעתך", "לאו", "כדבור", "דמי", "למה", "מהרהר"]
def paragraph18 : List String := ["אלא", "מאי", "הרהור", "כדבור", "דמי", "יוציא", "בשפתיו"]
def paragraph19 : List String := ["כדאשכחן", "בסיני"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev fulfills (thoughtIsSpeech uttered : Bool) : Bool := uttered || thoughtIsSpeech
abbrev mustContemplate (impure sinaiPrecedent : Bool) : Bool := impure && sinaiPrecedent

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 4 = ["אמר", "רבינא", "זאת", "אומרת"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 18).take 5 = ["הרהור", "כדבור", "דמי", "יוציא", "בשפתיו"]) ∧
    (fulfills true u = true ∧ fulfills false false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (s : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 23).take 2 = ["כדאשכחן", "בסיני"]) ∧
    (mustContemplate true true = true ∧ mustContemplate false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThoughtIsNotLikeSpeech

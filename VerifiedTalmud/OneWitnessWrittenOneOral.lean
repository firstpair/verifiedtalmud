import VerifiedTalmud.Catalog
/-! 165a:11–12. The numbers count witnesses in writing and orally. Abaye counts only the signatures on the document, so one signed and one oral fall short of two. The same definitions. Ameimar counts the oral witness with the signed one, reaching two. -/
namespace Talmud.OneWitnessWrittenOneOral
open Catalog

def paragraph11 : List String := ["אמר", "אביי", "לא", "נצרכא", "דאפי'", "עד", "אחד", "בכתב", "ועד", "אחד", "בפה"]
def paragraph12 : List String := ["אמימר", "אכשר", "בעד", "אחד", "בכתב", "ועד", "אחד", "על", "פה", "א\"ל", "רב", "אשי", "לאמימר", "והא", "דאביי", "מאי", "א\"ל", "לא", "שמיע", "לי", "כלומר", "לא", "סבירא", "לי"]

def words : List String := paragraph11 ++ paragraph12
abbrev counted (abayeView : Bool) (written oral : Nat) : Nat := if abayeView then written else written + oral
abbrev validDoc (abayeView : Bool) (written oral : Nat) : Bool := decide (2 ≤ counted abayeView written oral)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «amemar» then decide ((words.drop 11).take 1 = ["אמימר"]) else
  if p = «rav-ashi» then decide ((words.drop 21).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 4).take 7 = ["דאפי'", "עד", "אחד", "בכתב", "ועד", "אחד", "בפה"]) ∧
    (counted true 1 1 = 1 ∧ validDoc true 1 1 = false ∧ validDoc true 2 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 11).take 9 = ["אמימר", "אכשר", "בעד", "אחד", "בכתב", "ועד", "אחד", "על", "פה"]) ∧
    (counted false 1 1 = 2 ∧ validDoc false 1 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneWitnessWrittenOneOral

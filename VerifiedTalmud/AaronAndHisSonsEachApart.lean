import VerifiedTalmud.Catalog
/-! 51b:7–8. “Which they shall offer” teaches that Aaron brings his own and his sons their own: two offerings, not one. The first flag marks that the High Priest is already stated in “the anointed priest in his stead”, the second the word “his sons”. Since the High Priest is stated, “his sons” are ordinary priests. -/
namespace Talmud.AaronAndHisSonsEachApart
open Catalog

def paragraph7 : List String := ["האי", "מיבעי", "ליה", "לכדתניא", "(ויקרא", "ו,", "יג)", "זה", "קרבן", "אהרן", "ובניו", "אשר", "יקריבו", "לה'", "ביום", "המשח", "אותו", "יכול", "יהו", "אהרן", "ובניו", "מקריבין", "קרבן", "אחד", "ת\"ל", "אשר", "יקריבו", "לה'", "אהרן", "בפני", "עצמו", "ובניו", "בפני", "עצמן", "בניו", "אלו", "כהנים", "הדיוטות"]
def paragraph8 : List String := ["אתה", "אומר", "כהנים", "הדיוטות", "או", "אינו", "אלא", "כהנים", "גדולים", "כשהוא", "אומר", "והכהן", "המשיח", "תחתיו", "מבניו", "הרי", "כ\"ג", "אמור", "הא", "מה", "אני", "מקיים", "בניו", "אלו", "כהנים", "הדיוטות"]

def words : List String := paragraph7 ++ paragraph8
abbrev offerings (aaronApart sonsApart : Bool) : Nat := (if aaronApart then 1 else 0) + (if sonsApart then 1 else 0)
abbrev sonsOrdinary (highPriestStated sonsTerm : Bool) : Bool := highPriestStated && sonsTerm

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 9).take 1 = ["אהרן"]) else
  false

theorem textualCase  :
    (inPassage «aaron» = true ∧
     (words.drop 28).take 6 = ["אהרן", "בפני", "עצמו", "ובניו", "בפני", "עצמן"]) ∧
    (offerings true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h s : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 47).take 6 = ["כשהוא", "אומר", "והכהן", "המשיח", "תחתיו", "מבניו"]) ∧
    (sonsOrdinary h s = true ↔ h = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

end Talmud.AaronAndHisSonsEachApart

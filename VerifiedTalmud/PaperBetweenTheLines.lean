import VerifiedTalmud.Catalog
/-! 20b:7–8. The flags mark that he keeps the paper and that he gives the bill on condition she return it. Keeping the paper invalidates the divorce; a condition to return it does not. The flags mark a dilemma and that it ends in teiku. Rav Pappa’s question about the space between lines and words stands unresolved. -/
namespace Talmud.PaperBetweenTheLines
open Catalog

def paragraph7 : List String := ["ת\"ר", "הרי", "זה", "גיטך", "והנייר", "שלי", "אינה", "מגורשת", "על", "מנת", "שתחזירי", "לי", "את", "הנייר", "הרי", "זו", "מגורשת"]
def paragraph8 : List String := ["בעי", "רב", "פפא", "בין", "שיטה", "לשיטה", "ובין", "תיבה", "לתיבה", "מאי", "תיקו"]

def words : List String := paragraph7 ++ paragraph8
abbrev divorced (paperRetained onCondition : Bool) : Bool := !paperRetained || onCondition
abbrev resolved (dilemma teiku : Bool) : Bool := !(dilemma && teiku)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 17).take 3 = ["בעי", "רב", "פפא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 8).take 9 = ["על", "מנת", "שתחזירי", "לי", "את", "הנייר", "הרי", "זו", "מגורשת"]) ∧
    (divorced true false = false ∧ divorced true true = true ∧ divorced false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 20).take 8 = ["בין", "שיטה", "לשיטה", "ובין", "תיבה", "לתיבה", "מאי", "תיקו"]) ∧
    (resolved true true = false ∧ resolved false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.PaperBetweenTheLines

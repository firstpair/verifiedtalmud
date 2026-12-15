import VerifiedTalmud.Catalog
/-! 4a:3–4. Without explicit nullification, compare straw intended to remain with unspecified earth, and earth intended for removal with unspecified straw. True selects unspecified earth and false selects straw intended to remain. Contrast the initial inference that neither would count. -/
namespace Talmud.YoseiOnStrawAndUnspecifiedEarth
open Catalog

def paragraph3 : List String := ["תבן", "ואין", "עתיד", "לפנותו", "ועפר", "סתם", "מחלוקת", "ר'", "יוסי", "ורבנן", "דתנן", "בית", "שמילאהו", "תבן", "או", "צרורות", "וביטלו", "מבוטל"]
def paragraph4 : List String := ["ביטלו", "אין", "לא", "ביטלו", "לא", "ותני", "עלה", "רבי", "יוסי", "אומר", "תבן", "ואין", "עתיד", "לפנותו", "הרי", "הוא", "כעפר", "סתם", "ובטל", "עפר", "ועתיד", "לפנותו", "הרי", "הוא", "כסתם", "תבן", "ולא", "בטיל"]

def words : List String := paragraph3 ++ paragraph4
inductive Plan where | keep | unspecified | remove deriving DecidableEq
open Plan
abbrev counts (earth : Bool) (plan : Plan) := plan = keep ∨ (earth = true ∧ plan = unspecified)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 25).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 28).take 9 = ["תבן", "ואין", "עתיד", "לפנותו", "הרי", "הוא", "כעפר", "סתם", "ובטל"] ∧
     (words.drop 37).take 9 = ["עפר", "ועתיד", "לפנותו", "הרי", "הוא", "כסתם", "תבן", "ולא", "בטיל"]) ∧
    (counts false keep ∧ counts true unspecified ∧ ¬ counts true remove ∧ ¬ counts false unspecified) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 18).take 5 = ["ביטלו", "אין", "לא", "ביטלו", "לא"] ∧
     (words.drop 25).take 3 = ["רבי", "יוסי", "אומר"]) ∧
    (counts e (if e then unspecified else keep)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.YoseiOnStrawAndUnspecifiedEarth

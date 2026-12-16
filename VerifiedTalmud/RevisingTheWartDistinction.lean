import VerifiedTalmud.Catalog
/-! 40b:12–14. In this proposal, location distinguishes a blemish of the eye from one on the body. The next objection concerns the further claim about fitness for sacrifice. The new proposal keeps both examples in the eye and distinguishes pupil from white. The test compares the resulting classifications without assuming the discussion ends here. -/
namespace Talmud.RevisingTheWartDistinction
open Catalog

def paragraph12 : List String := ["מכדי", "קרא", "סתמא", "מה", "לי", "בגופו", "ומה", "לי", "בעינו", "אלא", "לא", "קשיא", "הא", "דאית", "בה", "עצם", "הא", "דלית", "בה", "עצם"]
def paragraph13 : List String := ["דקרא", "דאית", "בה", "עצם", "מתני'", "דלית", "בה", "עצם", "בעינו", "הוי", "מומא", "בגופא", "לא", "הוי", "מומא"]
def paragraph14 : List String := ["ולית", "לה", "עצם", "בגופא", "פסולה", "הרי", "תלתול", "בעלמא", "הוא", "דתנן", "ר\"א", "אומר", "בעלי", "התילולין", "פסולין", "באדם", "וכשירין", "בבהמה", "אלא", "אידי", "ואידי", "בעינו", "ולא", "קשיא", "הא", "בשחור", "הא", "בלבן"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev first149 (bone eye : Bool) := bone || eye
abbrev second149 (eye pupil : Bool) := eye && pupil

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 45).take 1 = ["ר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 8 = ["הא", "דאית", "בה", "עצם", "הא", "דלית", "בה", "עצם"] ∧
     (words.drop 28).take 7 = ["בעינו", "הוי", "מומא", "בגופא", "לא", "הוי", "מומא"]) ∧
    (first149 false true = true ∧ first149 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 45).take 8 = ["ר\"א", "אומר", "בעלי", "התילולין", "פסולין", "באדם", "וכשירין", "בבהמה"] ∧
     (words.drop 53).take 10 = ["אלא", "אידי", "ואידי", "בעינו", "ולא", "קשיא", "הא", "בשחור", "הא", "בלבן"]) ∧
    (first149 false true ≠ second149 true p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RevisingTheWartDistinction

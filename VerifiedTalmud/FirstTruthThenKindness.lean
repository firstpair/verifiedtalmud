import VerifiedTalmud.Catalog
/-! 17b:3–4. Stage 0 is judgment and the last stage is punishment. At first God pays according to deeds; in the end kindness prevails. Rabbi Elazar is Rabbi Elazar ben Pedat. “Truth” at first, “abundant in kindness” in the end. The two readings, אילפי and אילפא, are spellings of the one Sage Ilfa. -/
namespace Talmud.FirstTruthThenKindness
open Catalog

def paragraph3 : List String := ["רבי", "אלעזר", "רמי", "כתיב", "(תהלים", "סב,", "יג)", "ולך", "ה'", "חסד", "וכתיב", "כי", "אתה", "תשלם", "לאיש", "כמעשהו", "בתחלה", "כי", "אתה", "תשלם", "כמעשהו", "ולבסוף", "ולך", "ה'", "חסד"]
def paragraph4 : List String := ["אילפי", "ואמרי", "לה", "אילפא", "רמי", "כתיב", "(שמות", "לד,", "ו)", "ורב", "חסד", "וכתיב", "ואמת", "בתחלה", "ואמת", "ולבסוף", "ורב", "חסד"]

def words : List String := paragraph3 ++ paragraph4
abbrev kindnessAt (stage last : Nat) : Prop := stage = last ∧ last > 0
abbrev truthAt (stage last : Nat) : Prop := stage = 0 ∧ last > 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 2 = ["רבי", "אלעזר"]) else
  if p = «ilfa» then decide ((words.drop 28).take 1 = ["אילפא"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «ilfa» = true ∧
     (words.drop 16).take 9 = ["בתחלה", "כי", "אתה", "תשלם", "כמעשהו", "ולבסוף", "ולך", "ה'", "חסד"]) ∧
    (kindnessAt (k + 1) (k + 1) ∧ ¬ kindnessAt 0 (k + 1)) := by
  refine ⟨by decide, ?_⟩
  unfold kindnessAt
  omega

theorem consequence (k : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «ilfa» = true ∧
     (words.drop 38).take 5 = ["בתחלה", "ואמת", "ולבסוף", "ורב", "חסד"]) ∧
    (truthAt 0 (k + 1) ∧ ¬ truthAt (k + 1) (k + 1)) := by
  refine ⟨by decide, ?_⟩
  unfold truthAt
  omega

end Talmud.FirstTruthThenKindness

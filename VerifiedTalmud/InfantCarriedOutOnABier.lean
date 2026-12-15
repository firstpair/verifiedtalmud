import VerifiedTalmud.Catalog
/-! 24b:3–4. Ages are in years. Rabbi Akiva (written ר״ע): one year old with limbs of a two-year-old, or the reverse; both cases sum to three. The flags mark that the infant is carried out on a bier and that he was known to the public. For Rabbi Shimon ben Elazar public grief follows the bier. Rabbi Elazar ben Azarya, who ties it to being known, is named in the paragraph. -/
namespace Talmud.InfantCarriedOutOnABier
open Catalog

def paragraph3 : List String := ["בן", "י\"ב", "חדש", "יוצא", "במטה", "ר\"ע", "אומר", "הוא", "בן", "שנה", "ואבריו", "כבן", "שתים", "הוא", "בן", "שתים", "ואבריו", "כבן", "שנה", "יוצא", "במטה"]
def paragraph4 : List String := ["ר'", "שמעון", "בן", "אלעזר", "אומר", "היוצא", "במטה", "רבים", "מצהיבין", "עליו", "אינו", "יוצא", "במטה", "אין", "רבים", "מצהיבין", "עליו", "ר\"א", "בן", "עזריה", "אומר", "ניכר", "לרבים", "רבים", "מתעסקים", "עמו", "אינו", "ניכר", "לרבים", "אין", "רבים", "מתעסקים", "עמו"]

def words : List String := paragraph3 ++ paragraph4
abbrev onBierAkiva (age limbsAge : Nat) : Bool := age + limbsAge == 3
abbrev publicGrieves (onBier known : Bool) : Bool := onBier

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 5).take 1 = ["ר\"ע"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 22).take 3 = ["שמעון", "בן", "אלעזר"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 38).take 3 = ["ר\"א", "בן", "עזריה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 7).take 6 = ["הוא", "בן", "שנה", "ואבריו", "כבן", "שתים"]) ∧
    (onBierAkiva 1 2 = true ∧ onBierAkiva 2 1 = true ∧ onBierAkiva 1 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b k : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 26).take 5 = ["היוצא", "במטה", "רבים", "מצהיבין", "עליו"]) ∧
    (publicGrieves b k = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases k <;> decide

end Talmud.InfantCarriedOutOnABier

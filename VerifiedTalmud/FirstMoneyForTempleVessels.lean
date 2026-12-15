import VerifiedTalmud.Catalog
/-! 106b:6–7. The chamber collection leaves a remainder. Provided the initial withdrawal fits within the total, the two amounts recover the full fund. The definite article points to the first withdrawal. The competing interpretation selects the balance. The amounts can coincide even though the sources differ. -/
namespace Talmud.FirstMoneyForTempleVessels
open Catalog

def paragraph6 : List String := ["תנא", "דבי", "רבי", "ישמעאל", "כלי", "שרת", "באין", "מתרומת", "הלשכה", "שנאמר", "את", "שאר", "הכסף", "איזהו", "כסף", "שיש", "לו", "שיריים", "הוי", "אומר", "זה", "תרומת", "הלשכה"]
def paragraph7 : List String := ["ואימא", "שיריים", "גופייהו", "כדאמר", "רבא", "העולה", "עולה", "ראשונה", "ה\"נ", "הכסף", "כסף", "ראשון"]

def words : List String := paragraph6 ++ paragraph7
abbrev remainder (total first : Nat) := total - first
abbrev selected (firstReading : Bool) (total first : Nat) := if firstReading then first else remainder total first

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rava» then decide ((words.drop 27).take 1 = ["רבא"]) else
  false

theorem textualCase (f t : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 5 = ["איזהו", "כסף", "שיש", "לו", "שיריים"]) ∧
    (f ≤ t → f + remainder t f = t) := by
  refine ⟨by decide, ?_⟩
  unfold remainder; omega

theorem consequence (t f : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 26).take 5 = ["כדאמר", "רבא", "העולה", "עולה", "ראשונה"] ∧
     (words.drop 32).take 3 = ["הכסף", "כסף", "ראשון"]) ∧
    (selected true t f = f ∧ selected false t f = t - f) := by
  refine ⟨by decide, ?_⟩
  simp [selected,remainder]

end Talmud.FirstMoneyForTempleVessels

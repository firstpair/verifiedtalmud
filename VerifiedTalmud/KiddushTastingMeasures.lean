import VerifiedTalmud.Catalog
/-! 107a:11. The minimal taste and Rabbi Yose bar Yehuda’s measure disagree on exactly the positive amounts short of a cheekful. In whole units the measure transmitted by Rav Huna in Rav’s name and by Rav Giddel agrees with any positive taste for every amount only at a one-unit threshold. -/
namespace Talmud.KiddushTastingMeasures
open Catalog

def words : List String := ["מטעימת", "יין", "כל", "שהוא", "ר'", "יוסי", "בר", "יהודה", "אומר", "מלא", "לוגמא", "אמר", "רב", "הונא", "אמר", "רב", "וכן", "תני", "רב", "גידל", "דמן", "נרש", "המקדש", "וטעם", "מלא", "לוגמא", "יצא", "ואם", "לאו", "לא", "יצא"]

def anyTaste (x : Nat) := 0 < x
def sufficient (x cheek : Nat) := cheek ≤ x

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 5).take 3 = ["יוסי", "בר", "יהודה"]) else
  if p = «rav-huna» then decide ((words.drop 12).take 2 = ["רב", "הונא"]) else
  if p = «rav» then decide ((words.drop 15).take 2 = ["רב", "וכן"]) else
  if p = «rav-giddel» then decide ((words.drop 18).take 2 = ["רב", "גידל"]) else
  false

theorem textualCase (x c : Nat) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-giddel» = true ∧
     (words.drop 0).take 4 = ["מטעימת", "יין", "כל", "שהוא"] ∧
     (words.drop 9).take 2 = ["מלא", "לוגמא"]) ∧
    (0 < c → (¬ (anyTaste x ↔ sufficient x c) ↔ 0 < x ∧ x < c)) := by
  refine ⟨by decide, ?_⟩
  unfold anyTaste sufficient
  omega

theorem consequence (c : Nat) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-giddel» = true ∧
     (words.drop 22).take 9 = ["המקדש", "וטעם", "מלא", "לוגמא", "יצא", "ואם", "לאו", "לא", "יצא"]) ∧
    (0 < c → ((∀ n, sufficient n c ↔ anyTaste n) ↔ c = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient anyTaste
  intro hc
  constructor
  · intro h
    specialize h 1
    omega
  · intro h n
    omega

end Talmud.KiddushTastingMeasures

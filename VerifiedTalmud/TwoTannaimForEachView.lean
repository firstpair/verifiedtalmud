import VerifiedTalmud.Catalog
/-! 3a:1–3. The contradiction between two statements of Rabbi Meir is resolved by two transmitters. Two transmitters, or else the first clause is not his. -/
namespace Talmud.TwoTannaimForEachView
open Catalog

def paragraph1 : List String := ["קשיא", "דרבי", "מאיר", "אדרבי", "מאיר", "תרי", "תנאי", "אליבא", "דרבי", "מאיר"]
def paragraph2 : List String := ["קשיא", "דרבי", "אליעזר", "אדרבי", "אליעזר"]
def paragraph3 : List String := ["תרי", "תנאי", "אליבא", "דרבי", "אליעזר", "ואיבעית", "אימא", "רישא", "לאו", "רבי", "אליעזר", "היא:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev versions (resolvedByTwoTannaim : Bool) : Nat := if resolvedByTwoTannaim then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 2 = ["דרבי", "מאיר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 11).take 2 = ["דרבי", "אליעזר"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 5 = ["תרי", "תנאי", "אליבא", "דרבי", "מאיר"]) ∧
    (n = versions true → n = 2) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 15).take 12 = ["תרי", "תנאי", "אליבא", "דרבי", "אליעזר", "ואיבעית", "אימא", "רישא", "לאו", "רבי", "אליעזר", "היא:"]) ∧
    (a = 1 → b = 1 → a + b = versions true) := by
  refine ⟨by decide, ?_⟩
  intro h1 h2
  subst h1 h2
  decide

end Talmud.TwoTannaimForEachView

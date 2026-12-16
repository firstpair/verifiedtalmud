import VerifiedTalmud.Catalog
/-! 35b:1–2. Use increasing ranks of importance. The suggested reading of Ezekiel requires a strict increase and rules out an inferior replacement. For any initial positive rank, the answer’s lower alternative also gives a different rank. The adjective other alone cannot choose between the two. -/
namespace Talmud.TheRankOfTheOtherGarments
open Catalog

def paragraph1 : List String := ["מיתיבי", "(יחזקאל", "מד,", "יט)", "ולבשו", "בגדים", "אחרים", "ולא", "יקדשו", "את", "העם", "בבגדיהם"]
def paragraph2 : List String := ["מאי", "לאו", "אחרים", "חשובין", "מהן", "לא", "אחרים", "פחותים", "מהן"]

def words : List String := paragraph1 ++ paragraph2
abbrev higher335 (first other : Nat) := first < other
abbrev lower335 (first other : Nat) := other < first

def inPassage (p : Person) : Bool :=
  if p = «ezekiel» then decide ((words.drop 1).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «ezekiel» = true ∧
     (words.drop 4).take 3 = ["ולבשו", "בגדים", "אחרים"] ∧
     (words.drop 12).take 5 = ["מאי", "לאו", "אחרים", "חשובין", "מהן"]) ∧
    (higher335 a b → a ≠ b ∧ ¬ lower335 a b) := by
  refine ⟨by decide, ?_⟩
  unfold higher335 lower335
  omega

theorem consequence (a : Nat) :
    (inPassage «ezekiel» = true ∧
     (words.drop 17).take 4 = ["לא", "אחרים", "פחותים", "מהן"]) ∧
    (a > 0 → lower335 a (a-1) ∧ higher335 a (a+1) ∧ a-1 ≠ a) := by
  refine ⟨by decide, ?_⟩
  unfold lower335 higher335
  omega

end Talmud.TheRankOfTheOtherGarments

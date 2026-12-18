import VerifiedTalmud.Catalog
/-! 102b:5. Use true for the Heaven side of the exposition and false for the idolatry side. Pair each with chapter and verse in Proverbs or Psalms respectively. The paternal comparison uses Psalms 103:13 for attachment to idolatry. The assignment distinguishes the two roles. -/
namespace Talmud.AhabBrotherAndFatherInTheWordplay
open Catalog

def words : List String := ["אחאב", "אח", "לשמים", "אב", "לעבודת", "כוכבים", "אח", "לשמים", "דכתיב", "(משלי", "יז,", "יז)", "אח", "לצרה", "יולד", "אב", "לעבודת", "כוכבים", "דכתיב", "(תהלים", "קג,", "יג)", "כרחם", "אב", "על", "בנים"]

inductive Relation1593 where | brother | father deriving DecidableEq
abbrev reading1593 (r : Relation1593) := match r with | .brother => (true,17,17) | .father => (false,103,13)

def inPassage (p : Person) : Bool :=
  if p = «ahab» then decide ((words.drop 0).take 1 = ["אחאב"]) else
  false

theorem textualCase  :
    (inPassage «ahab» = true ∧
     (words.drop 6).take 9 = ["אח", "לשמים", "דכתיב", "(משלי", "יז,", "יז)", "אח", "לצרה", "יולד"]) ∧
    (reading1593 .brother = (true,17,17) ∧ reading1593 .father ≠ (true,17,17)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Relation1593) :
    (inPassage «ahab» = true ∧
     (words.drop 15).take 11 = ["אב", "לעבודת", "כוכבים", "דכתיב", "(תהלים", "קג,", "יג)", "כרחם", "אב", "על", "בנים"]) ∧
    (reading1593 r = (false,103,13) ↔ r = .father) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AhabBrotherAndFatherInTheWordplay

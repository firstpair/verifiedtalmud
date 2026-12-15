import VerifiedTalmud.Catalog
/-! 13a:15–16. Take the citation from Jeremiah as the proposed single-offense witness. Compare the same oath-only observation with a single other offense that falls short of the remaining group. The follow-up objection stays open. -/
namespace Talmud.TheOathAndTheOtherOffenses
open Catalog

def paragraph15 : List String := ["ואימא", "עד", "דעביד", "לכולהו", "לא", "סלקא", "דעתך", "דכתיב", "(ירמיהו", "כג,", "י)", "כי", "מפני", "אלה", "אבלה", "הארץ"]
def paragraph16 : List String := ["ואימא", "אלה", "לחוד", "והנך", "לחודיהון"]

def words : List String := paragraph15 ++ paragraph16
abbrev all59 (oath others : Bool) := oath && others
abbrev separate59 (oath others : Bool) := oath || others
abbrev each59 (oath one : Bool) := oath || one

def inPassage (p : Person) : Bool :=
  if p = «jeremiah» then decide ((words.drop 8).take 1 = ["(ירמיהו"]) else
  false

theorem textualCase  :
    (inPassage «jeremiah» = true ∧
     (words.drop 0).take 4 = ["ואימא", "עד", "דעביד", "לכולהו"] ∧
     (words.drop 11).take 5 = ["כי", "מפני", "אלה", "אבלה", "הארץ"]) ∧
    (all59 true false = false ∧ separate59 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «jeremiah» = true ∧
     (words.drop 16).take 5 = ["ואימא", "אלה", "לחוד", "והנך", "לחודיהון"]) ∧
    (separate59 true false = each59 true false ∧ separate59 false false ≠ each59 false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheOathAndTheOtherOffenses

import VerifiedTalmud.Catalog
/-! 20a:12. Ulla reports Rabbi Elazar’s distinction. Compare the acts that form the letters, holding legibility fixed. Directly cutting the letter strokes qualifies in the aligned explanation. -/
namespace Talmud.EngravedStrokesAndRaisedLetters
open Catalog

def words : List String := ["אמר", "עולא", "אמר", "רבי", "אלעזר", "לא", "קשיא", "הא", "דחק", "תוכות", "הא", "דחק", "יריכות"]

inductive Cut where | background | strokes deriving DecidableEq
abbrev countsAsWriting (c : Cut) := c = .strokes

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["עולא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 5 = ["אמר", "עולא", "אמר", "רבי", "אלעזר"] ∧
     (words.drop 7).take 3 = ["הא", "דחק", "תוכות"]) ∧
    (¬ countsAsWriting .background) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Cut) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 10).take 3 = ["הא", "דחק", "יריכות"]) ∧
    (countsAsWriting c ↔ c ≠ .background) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.EngravedStrokesAndRaisedLetters

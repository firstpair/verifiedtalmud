import VerifiedTalmud.Catalog
/-! 10b:2. Judah’s identification precedes the clause concerning the covered face. The objection opens with the reason and ends with the identification, challenging the apparent causal reading of the verse. -/
namespace Talmud.JudahAndTheQuestionAboutTheVeil
open Catalog

def words : List String := ["(בראשית", "לח,", "טו)", "ויראה", "יהודה", "ויחשבה", "לזונה", "כי", "כסתה", "פניה", "משום", "דכסתה", "פניה", "חשבה", "לזונה"]

abbrev verse278 := words.take 10
abbrev question278 := words.drop 10

def inPassage (p : Person) : Bool :=
  if p = «judah» then decide ((words.drop 4).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «judah» = true ∧
     (words.drop 3).take 7 = ["ויראה", "יהודה", "ויחשבה", "לזונה", "כי", "כסתה", "פניה"]) ∧
    (verse278.drop 5 = ["ויחשבה","לזונה","כי","כסתה","פניה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «judah» = true ∧
     (words.drop 10).take 5 = ["משום", "דכסתה", "פניה", "חשבה", "לזונה"]) ∧
    (question278 = ["משום","דכסתה","פניה","חשבה","לזונה"] ∧ question278.getLast? = some "לזונה") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudahAndTheQuestionAboutTheVeil

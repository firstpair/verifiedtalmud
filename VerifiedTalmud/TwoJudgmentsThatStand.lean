import VerifiedTalmud.Catalog
/-! 124a:9. Read the standalone title Rabbi as the Nasi. Model recognition after judgment. Other denotes a ground outside the report. No ruling on its legal validity is implied. -/
namespace Talmud.TwoJudgmentsThatStand
open Catalog

def words : List String := ["אמר", "רבה", "בר", "חנא", "אמר", "ר'", "חייא", "עשה", "כדברי", "רבי", "עשה", "כדברי", "חכמים", "עשה"]

inductive Basis where | nasi | sages | other deriving DecidableEq
abbrev upheld (b : Basis) := b == Basis.nasi || b == Basis.sages

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-hanah» then decide ((words.drop 1).take 3 = ["רבה", "בר", "חנא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 5).take 2 = ["ר'", "חייא"]) else
  if p = «rabi» then decide ((words.drop 9).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-hanah» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 7 = ["אמר", "רבה", "בר", "חנא", "אמר", "ר'", "חייא"] ∧
     (words.drop 7).take 4 = ["עשה", "כדברי", "רבי", "עשה"]) ∧
    (upheld Basis.nasi = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Basis) :
    (inPassage «rabbah-b-hanah» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 11).take 3 = ["כדברי", "חכמים", "עשה"]) ∧
    (upheld b = true ↔ b = Basis.nasi ∨ b = Basis.sages) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TwoJudgmentsThatStand

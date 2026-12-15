import VerifiedTalmud.Catalog
/-! 34b:5. His source is “or sacrifice”. The other derivation uses the wording about blood being imputed. The proof phrases differ while the included act coincides. The source order follows the closing comparison. -/
namespace Talmud.TwoProofsForSprinklingOutside
open Catalog

def words : List String := ["ר\"ע", "אומר", "(ויקרא", "יז,", "ח)", "או", "זבח", "לרבות", "את", "הזורק", "ותרוייהו", "מאי", "קא", "מרבו", "זריקה", "מר", "מייתי", "לה", "מדם", "יחשב", "ומר", "מייתי", "לה", "מאו", "זבח"]

abbrev deductions := [("blood imputed","sprinkling"),("or sacrifice","sprinkling")]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 1 = ["ר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 2 = ["ר\"ע", "אומר"] ∧
     (words.drop 5).take 5 = ["או", "זבח", "לרבות", "את", "הזורק"]) ∧
    (deductions.getLast? = some ("or sacrifice","sprinkling")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 10 = ["מר", "מייתי", "לה", "מדם", "יחשב", "ומר", "מייתי", "לה", "מאו", "זבח"]) ∧
    ((deductions.map Prod.fst).Nodup ∧ deductions.map Prod.snd = ["sprinkling","sprinkling"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoProofsForSprinklingOutside

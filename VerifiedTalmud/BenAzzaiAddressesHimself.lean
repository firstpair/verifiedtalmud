import VerifiedTalmud.Catalog
/-! 74b:8–9. Separate the attribution from the second-person address after the lament formula. Distinguish the teacher at the end of the report from the opening question about its relevance. -/
namespace Talmud.BenAzzaiAddressesHimself
open Catalog

def paragraph8 : List String := ["בלשון", "הזה", "אמר", "בן", "עזאי", "חבל", "עליך", "בן", "עזאי", "שלא", "שימשת", "את", "ר\"ע"]
def paragraph9 : List String := ["מאי"]

def words : List String := paragraph8 ++ paragraph9
abbrev speaker := (paragraph8.drop 3).take 2
abbrev addressed := (paragraph8.drop 7).take 2
abbrev teacher := paragraph8.getLast?

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 3).take 2 = ["בן", "עזאי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 12).take 1 = ["ר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 9 = ["בלשון", "הזה", "אמר", "בן", "עזאי", "חבל", "עליך", "בן", "עזאי"]) ∧
    (speaker = ["בן","עזאי"] ∧ addressed = speaker) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 4 = ["שלא", "שימשת", "את", "ר\"ע"] ∧
     (words.drop 13).take 1 = ["מאי"]) ∧
    (teacher = some "ר\"ע" ∧ paragraph9 = ["מאי"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BenAzzaiAddressesHimself

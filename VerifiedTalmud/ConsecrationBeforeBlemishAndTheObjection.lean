import VerifiedTalmud.Catalog
/-! 33a:14–15. Reish Lakish faces a possible refutation. The model records which objection arises under each chronology. The question then becomes why Rabbi Shimon does not disagree. The passage raises this objection without resolving it here. -/
namespace Talmud.ConsecrationBeforeBlemishAndTheObjection
open Catalog

def paragraph14 : List String := ["אלא", "לימא", "תיהוי", "תיובתיה", "דר\"ל"]
def paragraph15 : List String := ["ר\"ל", "מוקים", "לה", "בשקדם", "הקדישן", "את", "מומן", "אי", "הכי", "ניפלוג", "ר\"ש", "עלה"]

def words : List String := paragraph14 ++ paragraph15
abbrev challenges (consecratedFirst : Bool) := if consecratedFirst then «shimon-bar-yochai» else «rabbi-shimon-b-lakish»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 1 = ["ר\"ל"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 15).take 1 = ["ר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 5 = ["אלא", "לימא", "תיהוי", "תיובתיה", "דר\"ל"]) ∧
    (challenges false = «rabbi-shimon-b-lakish») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 4 = ["בשקדם", "הקדישן", "את", "מומן"] ∧
     (words.drop 14).take 3 = ["ניפלוג", "ר\"ש", "עלה"]) ∧
    (challenges true = «shimon-bar-yochai» ∧ challenges true ≠ challenges false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConsecrationBeforeBlemishAndTheObjection

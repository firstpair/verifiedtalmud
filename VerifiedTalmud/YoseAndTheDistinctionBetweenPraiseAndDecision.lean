import VerifiedTalmud.Catalog
/-! 9a:2. For the two positions in Rav Naḥman’s report, selecting the praised teacher gives the complement of selecting the teacher followed in practice. The report refutes the implication from praise to acceptance, and it also refutes its converse. Each failure has a different witness. -/
namespace Talmud.YoseAndTheDistinctionBetweenPraiseAndDecision
open Catalog

def words : List String := ["והאמר", "רב", "יוסף", "בר", "מניומי", "אמר", "רב", "נחמן", "אע\"פ", "שקילס", "רבי", "יוסי", "את", "רבי", "שמעון", "הלכה", "כר'", "מאיר", "דתניא", "כשנאמרו", "דברים", "לפני", "ר'", "יוסי", "קרא", "עליו", "המקרא", "הזה", "(משלי", "כד,", "כו)", "שפתים", "ישק", "משיב", "דברים", "נכוחים"]

inductive Sage where
 | meir | shimon
 deriving DecidableEq
def praised (s : Sage) := s == .shimon
def followed (s : Sage) := s == .meir

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 6).take 2 = ["רב", "נחמן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 10).take 2 = ["רבי", "יוסי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 13).take 2 = ["רבי", "שמעון"]) else
  if p = «rabbi-meir» then decide ((words.drop 16).take 2 = ["כר'", "מאיר"]) else
  false

theorem textualCase (s : Sage) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 6 = ["שקילס", "רבי", "יוסי", "את", "רבי", "שמעון"] ∧
     (words.drop 15).take 3 = ["הלכה", "כר'", "מאיר"]) ∧
    (praised s = !(followed s)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 31).take 5 = ["שפתים", "ישק", "משיב", "דברים", "נכוחים"] ∧
     (words.drop 9).take 6 = ["שקילס", "רבי", "יוסי", "את", "רבי", "שמעון"]) ∧
    ((∃ s, praised s = true ∧ followed s = false) ∧ (∃ s, followed s = true ∧ praised s = false)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨⟨.shimon,rfl,rfl⟩,⟨.meir,rfl,rfl⟩⟩

end Talmud.YoseAndTheDistinctionBetweenPraiseAndDecision

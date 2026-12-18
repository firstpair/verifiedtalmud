import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 9a:11-13. Rabbi Meir ties the explanation to nursing while Rabbi Yose points to twenty-four months of recovery.
MODEL: Compare the proposed explanatory periods from birth using elapsed months and a fixed nursing duration.
-/
namespace Talmud.NursingRecoveryClock
open Catalog

def test (v : Person) (n t : Nat) := v=«rabbi-meir» ∧ t<n ∨ v=«rabbi-yose-b-chalafta» ∧ t<24

def attribution13 : List String := ["תניא", "נמי", "הכי", "דם", "נעכר", "ונעשה", "חלב", "דברי", "ר\"מ", "רבי", "יוסי", "אומר", "אבריה", "מתפרקין", "ואין", "נפשה", "חוזרת", "עליה", "עד", "עשרים", "וארבע", "חדש", "א\"ר", "אלעאי", "מאי", "טעמא", "דר\"מ", "דכתיב", "(איוב", "יד,", "ד)", "מי", "יתן", "טהור", "מטמא", "לא", "אחד"]

def participant (p : Person) : Bool :=
  if p = «rabbi-ilai-nursing» then decide ((attribution13.drop 22).take 2 = ["א\"ר", "אלעאי"]) else
  false

theorem criterion (n t : Nat) :
    (participant «rabbi-ilai-nursing» = true) ∧
    (test «rabbi-meir» n t ∧ ¬test «rabbi-yose-b-chalafta» n t ↔ 24≤t ∧ t<n) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (n : Nat) :
    (participant «rabbi-ilai-nursing» = true) ∧
    ((∀ t, test «rabbi-meir» n t ↔ test «rabbi-yose-b-chalafta» n t) ↔ n=24) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    have a:=h 24
    have b:=h n
    simp [test, «rabbi-meir», «rabbi-yose-b-chalafta»] at a b <;> omega
  · rintro rfl t
    simp [test, «rabbi-meir», «rabbi-yose-b-chalafta»]

end Talmud.NursingRecoveryClock

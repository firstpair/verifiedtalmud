import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 103a:11-13. Rabbi Ḥiyya bar Abba reports two and Rabbi Ammi proposes three. One explanation turns on concurrent applicability at emergence.
MODEL: Count independent instances under the proposed concurrence explanation only.
-/
namespace Talmud.ConcurrentGrounds
open Catalog

def test (v : Person) (ordinary disputed : Nat) := 2*ordinary+(if v=«rabbi-chiyya-b-abba» then 2*disputed else 3*disputed)

def attribution11 : List String := ["אמר", "ר'", "חייא", "בר", "אבא", "אמר", "ר'", "יוחנן", "אכל", "חלב", "מן", "החי", "מן", "הטרפה", "חייב", "שתים", "אמר", "ליה", "ר'", "אמי", "ולימא", "מר", "שלש", "שאני", "אומר", "שלש", "איתמר", "נמי", "אמר", "ר'", "אבהו", "א\"ר", "יוחנן", "אכל", "חלב", "מן", "החי", "מן", "הטרפה", "חייב", "שלש"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution11.drop 5).take 4 = ["אמר", "ר'", "יוחנן", "אכל"]) else
  if p = «rabbi-abahu» then decide ((attribution11.drop 26).take 5 = ["איתמר", "נמי", "אמר", "ר'", "אבהו"]) else
  false

theorem excess (a b : Nat) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-abahu» = true) ∧
    (test «rabbi-ammi» a b-test «rabbi-chiyya-b-abba» a b=b) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-ammi»] at * <;> omega

theorem composition (a b c d : Nat) (h : test «rabbi-chiyya-b-abba» a b=test «rabbi-chiyya-b-abba» c d) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-abahu» = true) ∧
    (test «rabbi-ammi» a b=test «rabbi-ammi» c d ↔ a=c ∧ b=d) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-ammi»] at * <;> omega

end Talmud.ConcurrentGrounds

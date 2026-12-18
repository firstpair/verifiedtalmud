import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 37a:13-14. Rabban Gamliel prescribes three blessings. Rabbi Akiva follows the majority and says one abridged blessing after dates.
MODEL: Count independent meals, ignoring unrelated blessings.
-/
namespace Talmud.DateBlessings
open Catalog

def test (v : Person) (meals : Nat) := if v=«rabban-gamliel» then 3*meals else meals

def attribution13 : List String := ["והתניא", "לבסוף", "ולא", "כלום", "אמר", "רב", "ששת", "לא", "קשיא", "הא", "ר\"ג", "והא", "רבנן", "דתניא", "זה", "הכלל", "כל", "שהוא", "משבעת", "המינים", "רבן", "גמליאל", "אומר", "שלש", "ברכות", "וחכמים", "אומרים", "ברכה", "אחת", "מעין", "שלש"]

def participant (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((attribution13.drop 5).take 2 = ["רב", "ששת"]) else
  false

theorem difference (n : Nat) :
    (participant «rav-sheshet» = true) ∧
    (test «rabban-gamliel» n-test «rabbi-akiva» n=2*n) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabban-gamliel»,«rabbi-akiva»] at * <;> omega

theorem coincidence (n m : Nat) :
    (participant «rav-sheshet» = true) ∧
    (test «rabban-gamliel» n=test «rabbi-akiva» m ↔ m=3*n) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabban-gamliel»,«rabbi-akiva»] at * <;> omega

end Talmud.DateBlessings

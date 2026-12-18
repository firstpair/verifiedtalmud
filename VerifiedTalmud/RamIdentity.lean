import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 70b:9-10. Rabbi treats the two mentions as one public ram. Rabbi Elazar son of Rabbi Shimon treats them as two.
MODEL: Aggregate independent years. Exclude personal offerings.
-/
namespace Talmud.RamIdentity
open Catalog

def test (v : Person) (years : Nat) := if v=«rabi» then years else 2*years

def attribution9 : List String := ["דכולי", "עלמא", "מיהת", "חד", "איל", "הוא", "כמאן", "כר'", "דתניא", "ר'", "אומר", "איל", "אחד", "האמור", "כאן", "הוא", "האמור", "בחומש", "הפקודים", "ר'", "אלעזר", "בר'", "שמעון", "אומר", "שני", "אילים", "הן", "אחד", "האמור", "כאן", "ואחד", "האמור", "בחומש", "הפקודים"]

def participant (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((attribution9.drop 21).take 2 = ["בר'", "שמעון"]) else
  false

theorem mixed (a b : Nat) :
    (participant «shimon-bar-yochai» = true) ∧
    (test «rabi» a+test «rabbi-elazar-b-shimon» b=(a+b)+b) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> omega

theorem inverse (years count : Nat) :
    (participant «shimon-bar-yochai» = true) ∧
    ((∃ a b, a+b=years ∧ test «rabi» a+test «rabbi-elazar-b-shimon» b=count) ↔ years≤count ∧ count≤2*years) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨a,b,h,k⟩; simp [test,«rabi»,«rabbi-elazar-b-shimon»] at k; omega
  · intro h; exact ⟨2*years-count,count-years,by omega,by simp [test,«rabi»,«rabbi-elazar-b-shimon»]; omega⟩

end Talmud.RamIdentity

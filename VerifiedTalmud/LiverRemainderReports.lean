import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 43a:7-8. Two reports about Rabbi Yohanan yield conflicting requirements for remaining liver.
MODEL: Use positive integral units for an olive-bulk k. Switch between the express threshold and the inference from an anonymous mishna without combining the two traditions.
-/
namespace Talmud.LiverRemainderReports
open Catalog

def test (v : Person) (r : Prop) (k n : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (0<k ∧ 0<n ∧ (r → k≤n))

def attribution7 : List String := ["ואמר", "ר'", "יצחק", "ברבי", "יוסף", "אמר", "ר'", "יוחנן", "הלכה", "כדברי", "האומר", "כזית"]
def attribution8 : List String := ["ומי", "אמר", "רבי", "יוחנן", "הכי", "והאמר", "רבה", "בר", "בר", "חנה", "אמר", "ר'", "יוחנן", "הלכה", "כסתם", "משנה", "ותנן", "ניטלה", "הכבד", "ולא", "נשתייר", "הימנה", "כלום", "הא", "נשתייר", "כשרה", "אע\"ג", "דלא", "הוי", "כזית", "אמוראי", "נינהו", "ואליבא", "דר'", "יוחנן"]

def participant (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((attribution7.drop 1).take 4 = ["ר'", "יצחק", "ברבי", "יוסף"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((attribution8.drop 6).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem criterion (k n : Nat) :
    (participant «rav-yitzhak-b-yosef» = true ∧
     participant «rabbah-bar-bar-chanah» = true) ∧
    (test «rabbi-yochanan-b-napacha» False k n ∧ ¬test «rabbi-yochanan-b-napacha» True k n ↔ 0<n ∧ n<k) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem boundary (k n m : Nat) (q : test «rabbi-yochanan-b-napacha» False k n) :
    (participant «rav-yitzhak-b-yosef» = true ∧
     participant «rabbah-bar-bar-chanah» = true) ∧
    (test «rabbi-yochanan-b-napacha» True k (n+m) ↔ k-n≤m ∧ test «rabbi-yochanan-b-napacha» False k (n+m)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.LiverRemainderReports

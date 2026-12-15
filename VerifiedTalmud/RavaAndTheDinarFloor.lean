import VerifiedTalmud.Catalog
/-! 12a:3–4. Measure amounts in perutot and assume only that a dinar exceeds two. Use integer division for the half. Rava supplies a dignity rationale. Model the effect of the reported threshold without quantifying dignity. -/
namespace Talmud.RavaAndTheDinarFloor
open Catalog

def paragraph3 : List String := ["ואימא", "פלגא", "דדינר", "ואימא", "שתי", "פרוטות", "כיון", "דאפיקתיה", "מפרוטה", "אוקמה", "אדינר"]
def paragraph4 : List String := ["רבא", "אמר", "היינו", "טעמא", "דב\"ש", "שלא", "יהו", "בנות", "ישראל", "כהפקר:"]

def words : List String := paragraph3 ++ paragraph4
abbrev meetsFloor (d amount : Nat) := d ≤ amount

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 11).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["ואימא", "פלגא", "דדינר", "ואימא", "שתי", "פרוטות"] ∧
     (words.drop 9).take 2 = ["אוקמה", "אדינר"]) ∧
    (2 < d → ¬ meetsFloor d (d/2) ∧ ¬ meetsFloor d 2) := by
  refine ⟨by decide, ?_⟩
  unfold meetsFloor; omega

theorem consequence (d n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 10 = ["רבא", "אמר", "היינו", "טעמא", "דב\"ש", "שלא", "יהו", "בנות", "ישראל", "כהפקר:"]) ∧
    ((meetsFloor 1 n ∧ ¬ meetsFloor d n) ↔ 0 < n ∧ n < d) := by
  refine ⟨by decide, ?_⟩
  unfold meetsFloor; omega

end Talmud.RavaAndTheDinarFloor

import VerifiedTalmud.Catalog
/-! 6b:1–2. Use equal volume units with total a multiple of twenty-four. The translation supplies the ratio for a quarter-kav per sea. The first flag represents the earlier reduction rule and the second the later enactment for the case under discussion. -/
namespace Talmud.MixedSeedBeforeAndAfterTheEnactment
open Catalog

def paragraph1 : List String := ["רובע", "זרע", "ממין", "אחר", "ימעט"]
def paragraph2 : List String := ["והתניא", "התקינו", "שיהו", "מפקירין", "כל", "השדה", "כולה", "לא", "קשיא", "כאן", "קודם", "תקנה", "כאן", "לאחר", "תקנה"]

def words : List String := paragraph1 ++ paragraph2
abbrev threshold60 (other total : Nat) := total ≤ 24*other
abbrev response60 (later : Bool) := (decide (later = false),later)

theorem textualCase (n k : Nat) :
    ((words.drop 0).take 5 = ["רובע", "זרע", "ממין", "אחר", "ימעט"]) ∧
    (threshold60 n (24*k) ↔ k ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold threshold60
  omega

theorem consequence (p : Bool) :
    ((words.drop 6).take 6 = ["התקינו", "שיהו", "מפקירין", "כל", "השדה", "כולה"] ∧
     (words.drop 14).take 6 = ["כאן", "קודם", "תקנה", "כאן", "לאחר", "תקנה"]) ∧
    ((response60 p).1 ≠ (response60 p).2 ∧ (response60 p).2 = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MixedSeedBeforeAndAfterTheEnactment

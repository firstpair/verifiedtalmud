import VerifiedTalmud.Catalog
/-! 33a:8–10. The damages are offset and half the excess is paid; for two forewarned oxen the full excess. The number is the excess of one injury over the other. A person is always forewarned, so the one who did more damage pays the full difference between the two injuries. -/
namespace Talmud.OxenThatInjuredEachOther
open Catalog

def paragraph8 : List String := ["מתני׳", "שני", "שוורין", "תמין", "שחבלו", "זה", "את", "זה", "משלמין", "במותר", "חצי", "נזק", "שניהן", "מועדין", "משלמין", "במותר", "נזק", "שלם"]
def paragraph9 : List String := ["אחד", "תם", "ואחד", "מועד", "מועד", "בתם", "משלם", "במותר", "נ\"ש", "תם", "במועד", "משלם", "במותר", "חצי", "נזק"]
def paragraph10 : List String := ["וכן", "שני", "אנשים", "שחבלו", "זה", "בזה", "משלמין", "במותר", "נזק", "שלם"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev payment (innocuous : Bool) (excess : Nat) : Nat := if innocuous then excess / 2 else excess
abbrev excess (a b : Nat) : Nat := a - b

theorem textualCase (e : Nat) :
    ((words.drop 8).take 4 = ["משלמין", "במותר", "חצי", "נזק"]) ∧
    (payment true (2 * e) = e ∧ payment false e = e) := by
  refine ⟨by decide, ?_⟩
  simp [payment] <;> omega

theorem consequence (a b : Nat) :
    ((words.drop 33).take 10 = ["וכן", "שני", "אנשים", "שחבלו", "זה", "בזה", "משלמין", "במותר", "נזק", "שלם"]) ∧
    (b ≤ a → payment false (excess a b) + b = a) := by
  refine ⟨by decide, ?_⟩
  simp [payment, excess] <;> omega

end Talmud.OxenThatInjuredEachOther

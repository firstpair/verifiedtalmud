import VerifiedTalmud.Catalog
/-! 11b:1–2. Count silver units of the claim separately from the admission measured in perutot. The analogy also works in reverse. For an already sufficient count, the second requirement is significance. -/
namespace Talmud.NumberAndSignificanceInTheDepositVerse
open Catalog

def paragraph1 : List String := ["והרי", "טענה", "דכתיב", "(שמות", "כב,", "ו)", "כי", "יתן", "איש", "אל", "רעהו", "כסף", "או", "כלים", "לשמור", "ותנן", "שבועת", "הדיינין", "הטענה", "שתי", "כסף", "וההודאה", "שוה", "פרוטה"]
def paragraph2 : List String := ["התם", "דומיא", "דכלים", "מה", "כלים", "שנים", "אף", "כסף", "שנים", "ומה", "כסף", "דבר", "חשוב", "אף", "כלים", "דבר", "חשוב"]

def words : List String := paragraph1 ++ paragraph2
abbrev countMet (n : Nat) := 2 ≤ n
abbrev qualifies (n : Nat) (significant : Bool) := countMet n ∧ significant = true

theorem textualCase (n : Nat) :
    ((words.drop 18).take 6 = ["הטענה", "שתי", "כסף", "וההודאה", "שוה", "פרוטה"] ∧
     (words.drop 27).take 6 = ["מה", "כלים", "שנים", "אף", "כסף", "שנים"]) ∧
    (¬ countMet n ↔ n = 0 ∨ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold countMet
  omega

theorem consequence (n : Nat) (s : Bool) :
    ((words.drop 33).take 8 = ["ומה", "כסף", "דבר", "חשוב", "אף", "כלים", "דבר", "חשוב"]) ∧
    (qualifies (n+2) s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  unfold qualifies countMet; exact and_iff_right (by omega)

end Talmud.NumberAndSignificanceInTheDepositVerse

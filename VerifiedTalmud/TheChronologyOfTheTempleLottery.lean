import VerifiedTalmud.Catalog
/-! 23a:15. Use distinct ordered event indices. Both incidents presuppose the race was still in use. Place the response strictly after the second incident, leaving an interval for the initial assessment. Consecutive indices indicate order alone. -/
namespace Talmud.TheChronologyOfTheTempleLottery
open Catalog

def words : List String := ["וכיון", "דתקינו", "פייסא", "ארבע", "אמות", "מאי", "עבידתייהו", "אלא", "לעולם", "דשפיכות", "דמים", "קדים", "ומעיקרא", "סבור", "אקראי", "בעלמא", "הוא", "כיון", "דחזי", "אפילו", "ממילא", "אתו", "לידי", "סכנה", "תקינו", "רבנן", "פייסא"]

abbrev fits (first later lottery : Nat) := first < later ∧ later < lottery

theorem textualCase (a b l : Nat) :
    ((words.drop 0).take 7 = ["וכיון", "דתקינו", "פייסא", "ארבע", "אמות", "מאי", "עבידתייהו"]) ∧
    (fits a b l → ¬ l ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold fits; omega

theorem consequence (a b : Nat) :
    ((words.drop 12).take 5 = ["ומעיקרא", "סבור", "אקראי", "בעלמא", "הוא"] ∧
     (words.drop 24).take 3 = ["תקינו", "רבנן", "פייסא"]) ∧
    (a < b → fits a b (b+1)) := by
  refine ⟨by decide, ?_⟩
  unfold fits; omega

end Talmud.TheChronologyOfTheTempleLottery

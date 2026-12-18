import VerifiedTalmud.Catalog
/-! 75b:12. Apply the one-day baraita separately to the stipulated activity, service or nursing. Test a full-term reading for that same case before the proposed distinctions. Assume a positive full term in days, no intervening impediment and a monotone one-day minimum. -/
namespace Talmud.OneDayOfServiceOrNursing
open Catalog

def words : List String := ["גמ׳", "ומי", "בעינן", "כולי", "האי", "ורמינהי", "שמשתו", "יום", "אחד", "הניקתו", "יום", "אחד", "ה\"ז", "גט"]

abbrev met2140 (days required : Nat) := required ≤ days

theorem textualCase (t : Nat) :
    ((words.drop 1).take 13 = ["ומי", "בעינן", "כולי", "האי", "ורמינהי", "שמשתו", "יום", "אחד", "הניקתו", "יום", "אחד", "ה\"ז", "גט"]) ∧
    ((met2140 1 1 ∧ ¬ met2140 1 t) ↔ 1 < t) := by
  refine ⟨by decide, ?_⟩
  unfold met2140
  omega

theorem consequence (d t : Nat) :
    ((words.drop 6).take 8 = ["שמשתו", "יום", "אחד", "הניקתו", "יום", "אחד", "ה\"ז", "גט"]) ∧
    (1 ≤ t → ((met2140 d 1 ∧ ¬ met2140 d t) ↔ 0 < d ∧ d < t)) := by
  refine ⟨by decide, ?_⟩
  unfold met2140
  omega

end Talmud.OneDayOfServiceOrNursing

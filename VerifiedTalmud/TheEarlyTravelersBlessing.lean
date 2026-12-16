import VerifiedTalmud.Catalog
/-! 36a:7. Model the ordinary case and the early traveler together. For donning at or after the permitted time, the later event is donning itself. The traveler already wears the tefillin to prevent loss. Touching them and reciting the blessing waits until the proper time. -/
namespace Talmud.TheEarlyTravelersBlessing
open Catalog

def words : List String := ["ת\"ר", "תפילין", "מאימתי", "מברך", "עליהן", "משעת", "הנחתן", "כיצד", "היה", "משכים", "לצאת", "לדרך", "ומתיירא", "שמא", "יאבדו", "מניחן", "וכשיגיע", "זמנן", "ממשמש", "בהן", "ומברך", "עליהן"]

abbrev blessing178 (putOn earliest : Nat) := max putOn earliest

theorem textualCase (p e : Nat) :
    ((words.drop 1).take 6 = ["תפילין", "מאימתי", "מברך", "עליהן", "משעת", "הנחתן"] ∧
     (words.drop 8).take 4 = ["היה", "משכים", "לצאת", "לדרך"]) ∧
    (blessing178 p e = p ↔ e ≤ p) := by
  refine ⟨by decide, ?_⟩
  unfold blessing178; omega

theorem consequence (p e : Nat) :
    ((words.drop 12).take 10 = ["ומתיירא", "שמא", "יאבדו", "מניחן", "וכשיגיע", "זמנן", "ממשמש", "בהן", "ומברך", "עליהן"]) ∧
    (p < e → blessing178 p e = e ∧ p + (e-p) = blessing178 p e) := by
  refine ⟨by decide, ?_⟩
  unfold blessing178; omega

end Talmud.TheEarlyTravelersBlessing

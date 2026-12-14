import VerifiedTalmud.Catalog
/-! 45b:15. The flags record lesser guarding, proper guarding and the view of the Tanna cited by abbreviation, Rabbi Eliezer ben Yaakov, who exempts both a tam and a muad. Without that view, lesser guarding does not exempt, while proper guarding always does. -/
namespace Talmud.LesserGuardingForTamAndMuad
open Catalog

def words : List String := ["תניא", "ר\"א", "בן", "יעקב", "אומר", "אחד", "תם", "ואחד", "מועד", "ששמרו", "שמירה", "פחותה", "פטור"]

abbrev exempt (lesserGuard properGuard eliezerView : Bool) := properGuard || (eliezerView && lesserGuard)

theorem textualCase (e : Bool) :
    ((words.drop 5).take 8 = ["אחד", "תם", "ואחד", "מועד", "ששמרו", "שמירה", "פחותה", "פטור"]) ∧
    (exempt true false true = true ∧ exempt false false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (l e : Bool) :
    ((words.drop 9).take 3 = ["ששמרו", "שמירה", "פחותה"]) ∧
    (exempt true false false = false ∧ exempt l true e = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases e <;> decide

end Talmud.LesserGuardingForTamAndMuad

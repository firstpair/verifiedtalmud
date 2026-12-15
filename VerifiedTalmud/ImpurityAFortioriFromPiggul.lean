import VerifiedTalmud.Catalog
/-! 10b:2–3. Piggul needs one awareness, while eating sacred food in impurity needs two (before and after the lapse). The flag marks impurity. Piggul is stricter in three respects (one awareness, a fixed offering, never permitted from its general prohibition) and is limited to items with permitting factors; impurity is more lenient in all three, so it is limited all the more. The flag marks that the stricter case is limited. -/
namespace Talmud.ImpurityAFortioriFromPiggul
open Catalog

def paragraph2 : List String := ["ודין", "הוא", "ומה", "פיגול", "שהוא", "בידיעה", "אחת", "וקרבנו", "קבוע", "ולא", "הותר", "מכללו", "אין", "חייבין", "אלא", "על", "דבר", "שיש", "לו", "מתירין"]
def paragraph3 : List String := ["טומאה", "שהיא", "בשתי", "ידיעות", "וקרבנו", "עולה", "ויורד", "והותרה", "מכללה", "אינו", "דין", "שלא", "יהא", "חייב", "אלא", "על", "דבר", "שיש", "לו", "מתירין"]

def words : List String := paragraph2 ++ paragraph3
abbrev awarenesses (impurity : Bool) : Nat := if impurity then 2 else 1
abbrev aFortiori (stricterRestricted : Bool) (lenientPoints : Nat) : Bool := stricterRestricted && decide (lenientPoints = 3)

theorem textualCase  :
    ((words.drop 2).take 5 = ["ומה", "פיגול", "שהוא", "בידיעה", "אחת"]) ∧
    (awarenesses false = 1 ∧ awarenesses true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 29).take 11 = ["אינו", "דין", "שלא", "יהא", "חייב", "אלא", "על", "דבר", "שיש", "לו", "מתירין"]) ∧
    (aFortiori r 3 = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ImpurityAFortioriFromPiggul

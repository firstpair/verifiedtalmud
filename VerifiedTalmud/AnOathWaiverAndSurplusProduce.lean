import VerifiedTalmud.Catalog
/-! 9:3:4. The opening mishna concerns only the excess of collected produce over an entitlement. A waiver affects comparison of claims, leaving nothing to compare at or below the entitlement. Track the surplus for which a distinguishing reason remains, without assigning a winner. Different rank means the scriptural contrast in the reply. -/
namespace Talmud.AnOathWaiverAndSurplusProduce
open Catalog

def words : List String := ["הַגַּע", "עַצְמָךְ", "שֶׁפְּטוּרִין", "מִן", "הַשְּׁבוּעָה.", "זוֹ", "תוֹרָה", "וְזוֹ", "אֵינָהּ", "תּוֹרָה."]

abbrev surplus1077 (taken owed : Nat) := taken - owed
def disputed1077 (taken owed : Nat) (exempt differentRank : Bool) := if exempt && !differentRank then 0 else surplus1077 taken owed

theorem textualCase (t c : Nat) :
    ((words.drop 0).take 5 = ["הַגַּע", "עַצְמָךְ", "שֶׁפְּטוּרִין", "מִן", "הַשְּׁבוּעָה."]) ∧
    (surplus1077 t c = 0 ↔ t ≤ c) := by
  refine ⟨by decide, ?_⟩
  unfold surplus1077; omega

theorem consequence (t c : Nat) :
    ((words.drop 5).take 5 = ["זוֹ", "תוֹרָה", "וְזוֹ", "אֵינָהּ", "תּוֹרָה."]) ∧
    (disputed1077 t c true true ≠ disputed1077 t c true false ↔ c < t) := by
  refine ⟨by decide, ?_⟩
  simp [disputed1077, surplus1077] <;> omega

end Talmud.AnOathWaiverAndSurplusProduce

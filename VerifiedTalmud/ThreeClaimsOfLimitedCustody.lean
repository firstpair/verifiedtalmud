import VerifiedTalmud.Catalog
/-! 105b:3–6. Encode the three claims in order by zero, one and two. Each of the five contingencies listed in these objections identifies exactly one of the particular defenses cited here. The list does not describe all the laws of custody. All three asserted roles remove a possible exposure. No further role in this enumeration has a listed defense. This is the structural feature used by the analogy to a present object. -/
namespace Talmud.ThreeClaimsOfLimitedCustody
open Catalog

def paragraph3 : List String := ["מה", "טיבו", "אצלך", "שומר", "חנם", "אני", "עליו", "חייב", "שהרי", "פטר", "עצמו", "מגניבה", "ואבידה"]
def paragraph4 : List String := ["שומר", "שכר", "אני", "עליו", "חייב", "שהרי", "פטר", "עצמו", "משבורה", "ומתה"]
def paragraph5 : List String := ["שואל", "אני", "עליו", "חייב", "שהרי", "פטר", "עצמו", "ממתה", "מחמת", "מלאכה"]
def paragraph6 : List String := ["אלמא", "אע\"ג", "דהא", "קאים", "כיון", "דאי", "מיגניב", "ממונא", "קא", "כפר", "השתא", "נמי", "ממונא", "קא", "כפר", "הכא", "נמי", "אף", "על", "גב", "דעפרא", "בעלמא", "הוא", "כיון", "דאי", "מיגניב", "בעי", "שלומי", "ליה", "ממונא", "מעליא", "השתא", "נמי", "ממונא", "קא", "כפר", "ליה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
inductive Risk where
 | theft | loss | breakage | death | workDeath
 deriving DecidableEq
open Risk
def avoided (role : Nat) (r : Risk) := match r with
 | theft | loss => role == 0
 | breakage | death => role == 1
 | workDeath => role == 2

theorem textualCase (r : Risk) :
    ((words.drop 3).take 5 = ["שומר", "חנם", "אני", "עליו", "חייב"] ∧
     (words.drop 13).take 5 = ["שומר", "שכר", "אני", "עליו", "חייב"] ∧
     (words.drop 23).take 4 = ["שואל", "אני", "עליו", "חייב"] ∧
     (words.drop 30).take 3 = ["ממתה", "מחמת", "מלאכה"]) ∧
    (∃ n, n ≤ 2 ∧ avoided n r = true ∧ ∀ m, avoided m r = true → m = n) := by
  refine ⟨by decide, ?_⟩
  cases r <;> simp [avoided]

theorem consequence (n : Nat) :
    ((words.drop 11).take 2 = ["מגניבה", "ואבידה"] ∧
     (words.drop 21).take 2 = ["משבורה", "ומתה"] ∧
     (words.drop 37).take 6 = ["כיון", "דאי", "מיגניב", "ממונא", "קא", "כפר"]) ∧
    ((∃ r, avoided n r = true) ↔ n ≤ 2) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨r,h⟩; cases r <;> simp [avoided] at h <;> omega
  · intro h; match n with
    | 0 => exact ⟨theft,rfl⟩
    | 1 => exact ⟨breakage,rfl⟩
    | 2 => exact ⟨workDeath,rfl⟩
    | _+3 => omega

end Talmud.ThreeClaimsOfLimitedCustody

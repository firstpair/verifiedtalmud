import VerifiedTalmud.Catalog
/-! 55b:1–2. Compare the proposed inference and the reply as readings of the two clauses. The latter case has both features. The reply uses shame alone where the initial inference proposed calamity alone. Leave Rav Hamnuna unnumbered and his question separate. -/
namespace Talmud.WhichGroundStandsAlone
open Catalog

def paragraph1 : List String := ["מדסיפא", "תקלה", "וקלון", "רישא", "תקלה", "בלא", "קלון", "והיכי", "דמי", "עובד", "כוכבים", "הבא", "על", "הבהמה"]
def paragraph2 : List String := ["לא", "סיפא", "תקלה", "וקלון", "רישא", "הא", "קמ\"ל", "דאפילו", "קלון", "בלא", "תקלה", "נמי", "מיחייבי", "והיכי", "דמי", "ישראל", "הבא", "על", "הבהמה", "בשוגג", "וכדבעי", "רב", "המנונא"]

def words : List String := paragraph1 ++ paragraph2
abbrev explains (firstReading calamity shame : Bool) := if firstReading then calamity else shame

theorem textualCase (r : Bool) :
    ((words.drop 0).take 7 = ["מדסיפא", "תקלה", "וקלון", "רישא", "תקלה", "בלא", "קלון"] ∧
     (words.drop 14).take 4 = ["לא", "סיפא", "תקלה", "וקלון"]) ∧
    (explains r true true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c s : Bool) :
    ((words.drop 18).take 9 = ["רישא", "הא", "קמ\"ל", "דאפילו", "קלון", "בלא", "תקלה", "נמי", "מיחייבי"] ∧
     (words.drop 34).take 3 = ["וכדבעי", "רב", "המנונא"]) ∧
    (explains true c s ≠ explains false c s ↔ c ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.WhichGroundStandsAlone

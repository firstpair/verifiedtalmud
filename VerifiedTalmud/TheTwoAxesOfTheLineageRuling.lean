import VerifiedTalmud.Catalog
/-! 45b:8. Record the concluding ruling’s four cases of unflawed lineage. Both named paternal categories occur for either marital status of the Jewish mother. For each of the two named categories, changing the marital status stays within the enumerated ruling. No broader conclusion about other unions is assumed. -/
namespace Talmud.TheTwoAxesOfTheLineageRuling
open Catalog

def words : List String := ["והלכתא", "עובד", "כוכבים", "ועבד", "הבא", "על", "בת", "ישראל", "הולד", "כשר", "בין", "בפנויה", "בין", "באשת", "איש"]

abbrev cases313 := [("gentile","unmarried"),("gentile","married"),("slave","unmarried"),("slave","married")]
abbrev father313 (slave : Bool) := if slave then "slave" else "gentile"
abbrev mother313 (married : Bool) := if married then "married" else "unmarried"

theorem textualCase (m : Bool) :
    ((words.drop 1).take 9 = ["עובד", "כוכבים", "ועבד", "הבא", "על", "בת", "ישראל", "הולד", "כשר"]) ∧
    (("gentile",mother313 m) ∈ cases313 ∧ ("slave",mother313 m) ∈ cases313) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s m : Bool) :
    ((words.drop 10).take 5 = ["בין", "בפנויה", "בין", "באשת", "איש"]) ∧
    ((father313 s,mother313 m) ∈ cases313 ∧ (father313 s,mother313 (!m)) ∈ cases313) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

end Talmud.TheTwoAxesOfTheLineageRuling

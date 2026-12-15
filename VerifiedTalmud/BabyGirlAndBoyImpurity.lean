import VerifiedTalmud.Catalog
/-! 43b:27–28. The number is her age in days, the flag marks a boy. A girl of ten days can become a zava. A boy becomes impure with ziva from his first day, whatever his age in days. -/
namespace Talmud.BabyGirlAndBoyImpurity
open Catalog

def paragraph27 : List String := ["מתני׳", "תנוקת", "בת", "יום", "אחד", "מטמאה", "בנדה", "בת", "י'", "ימים", "מטמאה", "בזיבה"]
def paragraph28 : List String := ["תנוק", "בן", "יום", "אחד", "מטמא", "בזיבה", "ומטמא", "בנגעים", "ומטמא", "בטמא", "מת", "וזוקק", "ליבום", "ופוטר", "מן", "היבום", "ומאכיל", "בתרומה", "ופוסל", "(את)", "[מן]", "התרומה"]

def words : List String := paragraph27 ++ paragraph28
abbrev zivaPossible (days : Nat) (male : Bool) : Bool := male || decide (days ≥ 10)

theorem textualCase (m : Bool) :
    ((words.drop 10).take 2 = ["מטמאה", "בזיבה"]) ∧
    (zivaPossible 10 m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (d : Nat) :
    ((words.drop 12).take 6 = ["תנוק", "בן", "יום", "אחד", "מטמא", "בזיבה"]) ∧
    (zivaPossible d true = true) := by
  refine ⟨by decide, ?_⟩
  simp [zivaPossible]

end Talmud.BabyGirlAndBoyImpurity

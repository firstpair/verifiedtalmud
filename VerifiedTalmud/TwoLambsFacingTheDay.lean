import VerifiedTalmud.Catalog
/-! 62b:13–14. The numbers are the lambs in the morning and the afternoon. One lamb in the morning and the second in the afternoon make the day’s two, so “two for the day” must mean facing the day. Corner 1 is the north-west corner, 2 the north-east corner, each at the second ring. The morning lamb was slaughtered at the north-west corner, facing the sun in the east; the afternoon one at the north-east corner. -/
namespace Talmud.TwoLambsFacingTheDay
open Catalog

def paragraph13 : List String := ["אתה", "אומר", "כנגד", "היום", "או", "אינו", "אלא", "חובת", "היום", "כשהוא", "אומר", "את", "הכבש", "אחד", "תעשה", "בבקר", "ואת", "הכבש", "השני", "תעשה", "בין", "הערבים", "הרי", "חובת", "היום", "אמור", "ומה", "אני", "מקיים", "שנים", "ליום", "כנגד", "היום"]
def paragraph14 : List String := ["כיצד", "תמיד", "של", "שחר", "היה", "נשחט", "על", "קרן", "צפונית", "מערבית", "על", "טבעת", "שניה", "ושל", "בין", "הערבים", "היה", "נשחט", "על", "קרן", "מזרחית", "צפונית", "על", "טבעת", "שניה"]

def words : List String := paragraph13 ++ paragraph14
abbrev daily (morning evening : Nat) : Nat := morning + evening
abbrev corner (morning : Bool) : Nat := if morning then 1 else 2

theorem textualCase  :
    ((words.drop 11).take 11 = ["את", "הכבש", "אחד", "תעשה", "בבקר", "ואת", "הכבש", "השני", "תעשה", "בין", "הערבים"]) ∧
    (daily 1 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 9 = ["תמיד", "של", "שחר", "היה", "נשחט", "על", "קרן", "צפונית", "מערבית"]) ∧
    (corner true = 1 ∧ corner false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoLambsFacingTheDay

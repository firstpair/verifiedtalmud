import VerifiedTalmud.Catalog
/-! 31b:12–14. The first flag marks the sun in the east, the second slaughter at a western corner. Rav Hisda reads “two by day” as “opposite the day”: the two daily lambs are slaughtered facing the sun, so in the morning, with the sun in the east, the lamb is on the western side. The Hebrew dibbur in this paragraph names the northeast corner for the morning, while the mishna and the baraita below give the northwest. The flags are as above. The morning lamb at the northwest corner and the afternoon lamb, with the sun in the west, at the northeast corner, both at the second ring. -/
namespace Talmud.MorningLambOppositeTheSun
open Catalog

def paragraph12 : List String := ["של", "שחר", "היה", "נשחט", "על", "קרן", "מזרחית", "צפונית:", "מנא", "הני", "מילי", "אמר", "רב", "חסדא", "דאמר", "קרא", "(במדבר", "כח,", "ג)", "שנים", "ליום", "כנגד", "היום"]
def paragraph13 : List String := ["תניא", "נמי", "הכי", "שנים", "ליום", "כנגד", "היום", "אתה", "אומר", "נגד", "היום", "או", "אינו", "אלא", "חובת", "היום", "כשהוא", "אומר", "(במדבר", "כח,", "ד)", "את", "הכבש", "אחד", "תעשה", "בבקר", "ואת", "הכבש", "השני", "תעשה", "בין", "הערבים", "הרי", "חובת", "היום", "אמור", "הא", "מה", "אני", "מקיים", "שנים", "ליום", "נגד", "היום"]
def paragraph14 : List String := ["הא", "כיצד", "תמיד", "של", "שחר", "היה", "נשחט", "על", "קרן", "צפונית", "מערבית", "על", "טבעת", "שניה", "ושל", "בין", "הערבים", "היה", "נשחט", "על", "קרן", "צפונית", "מזרחית", "על", "טבעת", "שניה:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev opposite (sunInEast slaughterOnWest : Bool) := sunInEast == slaughterOnWest

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 11).take 4 = ["אמר", "רב", "חסדא", "דאמר"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 19).take 4 = ["שנים", "ליום", "כנגד", "היום"]) ∧
    (opposite true true = true ∧ opposite true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 81).take 12 = ["ושל", "בין", "הערבים", "היה", "נשחט", "על", "קרן", "צפונית", "מזרחית", "על", "טבעת", "שניה:"]) ∧
    (opposite false false = true ∧ opposite s (!s) = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MorningLambOppositeTheSun

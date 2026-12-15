import VerifiedTalmud.Catalog
/-! 11a:16–17. If one is an adult and one a minor, the minor is exempt; if one is awake and one asleep, the sleeper is exempt. The flags mark adult and awake. Rav Yehuda (א״ר יהודה in the Gemara; the English says Rav Yehuda) reads: in other relations the adult is liable, but with an espoused maidservant who is a minor the adult is also exempt, since the two are compared. The flag marks a minor partner. -/
namespace Talmud.MinorsAndSleepersInForbiddenRelations
open Catalog

def paragraph16 : List String := ["מתני׳", "כל", "עריות", "אחד", "גדול", "ואחד", "קטן", "קטן", "פטור", "אחד", "ער", "ואחד", "ישן", "ישן", "פטור", "אחד", "שוגג", "ואחד", "מזיד", "שוגג", "בחטאת", "ומזיד", "בהכרת:"]
def paragraph17 : List String := ["גמ׳", "והכא", "חייב", "קטן", "א\"ר", "יהודה", "הכי", "קתני", "כל", "עריות", "אחד", "גדול", "ואחד", "קטן", "קטן", "פטור", "וגדול", "חייב", "והכא", "גדול", "נמי", "פטור", "מ\"ט", "דהא", "מקשיין", "אהדדי"]

def words : List String := paragraph16 ++ paragraph17
abbrev liable (adult awake : Bool) : Bool := adult && awake
abbrev maidservantAdultExempt (p : Person) (minorPartner : Bool) : Bool := decide (p = «rav-yehudah-b-yechezkel») && minorPartner

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 27).take 2 = ["א\"ר", "יהודה"]) else
  false

theorem textualCase (a w : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 3).take 12 = ["אחד", "גדול", "ואחד", "קטן", "קטן", "פטור", "אחד", "ער", "ואחד", "ישן", "ישן", "פטור"]) ∧
    (liable false w = false ∧ liable a false = false ∧ liable true true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases w <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 29).take 16 = ["הכי", "קתני", "כל", "עריות", "אחד", "גדול", "ואחד", "קטן", "קטן", "פטור", "וגדול", "חייב", "והכא", "גדול", "נמי", "פטור"]) ∧
    (maidservantAdultExempt «rav-yehudah-b-yechezkel» m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MinorsAndSleepersInForbiddenRelations

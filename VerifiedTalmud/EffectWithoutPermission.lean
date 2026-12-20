import VerifiedTalmud.Catalog
/-! 2a:2, 2a:3. For an otherwise eligible substitution distinguish authorization from effect after the act. The second clause allows only one pair of truth values for those questions. Impose the verse’s prohibition and interpret the opening as Rav Yehuda does, concerning the power to confer substitute status. Neither of the two classes of people named is excluded. -/
namespace Talmud.EffectWithoutPermission
open Catalog

def paragraph2 : List String := ["גמ׳", "הא", "גופא", "קשיא", "אמרת", "הכל", "ממירין", "לכתחילה", "והדר", "תני", "לא", "שאדם", "רשאי", "להמיר", "(אלא", "שאם", "המיר", "מומר)", "דיעבד"]
def paragraph3 : List String := ["ותיסברא", "הכל", "ממירין", "לכתחילה", "אדקשיא", "לך", "ממתניתין", "תיקשי", "לך", "קרא", "דכתיב", "(ויקרא", "כז,", "י)", "לא", "יחליפנו", "ולא", "ימיר", "אותו"]
def context2ap4 : List String := ["אלא", "אמר", "רב", "יהודה", "הכי", "קתני", "הכל", "מתפיסין", "בתמורה", "אחד", "אנשים", "ואחד", "נשים", "לא", "שאדם", "רשאי", "להמיר", "שאם", "המיר", "מומר", "וסופג", "את", "הארבעים"]
def context2ap1 : List String := ["מתני׳", "הכל", "ממירין", "אחד", "אנשים", "ואחד", "נשים", "לא", "שאדם", "רשאי", "להמיר", "אלא", "שאם", "המיר", "מומר", "וסופג", "את", "הארבעים"]
def words : List String := paragraph2 ++ paragraph3

def reading (effect permission : Bool) := effect && !permission

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context2ap4.drop 1).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem twoReadings (e p : Bool) :
    ((context2ap1.drop 7).take 8 = ["לא", "שאדם", "רשאי", "להמיר", "אלא", "שאם", "המיר", "מומר"] ∧
     (words.drop 4).take 4 = ["אמרת", "הכל", "ממירין", "לכתחילה"] ∧
     (words.drop 18).take 1 = ["דיעבד"]) ∧
    (reading e p = true ↔ e = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases p <;> decide

theorem theProhibition (effective : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 33).take 5 = ["לא", "יחליפנו", "ולא", "ימיר", "אותו"]) ∧
    (reading effective false = effective ∧ reading effective true = false) := by
  refine ⟨by decide, ?_⟩
  cases effective <;> decide

end Talmud.EffectWithoutPermission

import VerifiedTalmud.Catalog
/-! 64b:3. Restrict attention to the two surviving counterparts. Compare Rav’s retention of eligibility with Rabbi Yoḥanan’s disqualification of the member whose mate died. For Rabbi Yoḥanan identify the goat that already stood with the first pair’s survivor. Only its counterpart in the replacement pair passes this particular filter. -/
namespace Talmud.WhichSecondGoatStands
open Catalog

def words : List String := ["ברייתא", "כוותיה", "דר'", "יוחנן", "דקתני", "שני", "איני", "יודע", "אם", "שני", "שבזוג", "ראשון", "אם", "שני", "שבזוג", "שני", "כשהוא", "אומר", "יעמד", "חי", "ולא", "שחבירו", "מת", "מאי", "משמע", "יעמד", "חי", "ולא", "שכבר", "עמד"]
def context64bp2 : List String := ["אמר", "רבא", "דיקא", "מתניתין", "כוותיה", "דרב", "וברייתא", "כוותיה", "דר'", "יוחנן", "מתניתין", "כוותיה", "דרב", "דקתני", "אם", "של", "שם", "מת", "זה", "שעלה", "עליו", "הגורל", "לשם", "יתקיים", "תחתיו", "ואידך", "כדקאי", "קאי"]


def retained (original mateDied disqualifies : Bool) :=
  !(original && mateDied && disqualifies)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rava» then decide ((context64bp2.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav» then decide ((context64bp2.drop 5).take 1 = ["דרב"]) else
  false

theorem originalSurvivor (o d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 8 = ["אם", "שני", "שבזוג", "ראשון", "אם", "שני", "שבזוג", "שני"]) ∧
    (retained o d false ≠ retained o d true ↔ o = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases d <;> decide

theorem alreadyStood (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 5 = ["יעמד", "חי", "ולא", "שכבר", "עמד"]) ∧
    (retained o true true = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.WhichSecondGoatStands

import VerifiedTalmud.Catalog
/-! 26b:9–11. The second flag marks cooking over the coals, which all permit. The second flag marks a result produced by a forbidden and a permitted cause together. The passage doubts that Rabbi forbids it. -/
namespace Talmud.BreadBakedWithForbiddenWood
open Catalog

def paragraph9 : List String := ["אפה", "בו", "את", "הפת", "רבי", "אומר", "הפת", "אסורה", "וחכמים", "אומרים", "הפת", "מותרת", "בישלה", "על", "גבי", "גחלים", "דברי", "הכל", "מותר"]
def paragraph10 : List String := ["והא", "תניא", "בין", "חדש", "ובין", "ישן", "יוצן", "לא", "קשיא", "הא", "רבי", "והא", "רבנן"]
def paragraph11 : List String := ["אימור", "דשמעת", "ליה", "לרבי", "משום", "דיש", "שבח", "עצים", "בפת", "זה", "וזה", "גורם", "מי", "שמעת", "ליה", "אלא", "לא", "קשיא", "הא", "ר'", "אליעזר", "הא", "רבנן"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev rabbiForbids (bakedWithTheWood overCoals : Bool) := bakedWithTheWood && !overCoals
abbrev forbidden (woodBenefitInBread jointCause : Bool) := woodBenefitInBread && !jointCause

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 4).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 4).take 8 = ["רבי", "אומר", "הפת", "אסורה", "וחכמים", "אומרים", "הפת", "מותרת"] ∧
     (words.drop 12).take 7 = ["בישלה", "על", "גבי", "גחלים", "דברי", "הכל", "מותר"]) ∧
    (rabbiForbids true c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (j : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 36).take 5 = ["משום", "דיש", "שבח", "עצים", "בפת"]) ∧
    (forbidden true j = true ↔ j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.BreadBakedWithForbiddenWood

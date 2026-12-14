import VerifiedTalmud.Catalog
/-! 68a:11–12. The first flag marks that the mother needs hot water, the second that it is wanted for the baby. Rava permits it only through the mother’s need. The first flag marks that she eats dates, the second that it is a mere craving. Rav Mesharshiya objects that she eats dates; Rava answers that it is a mere craving, which shows nothing. -/
namespace Talmud.HotWaterForTheBabysMother
open Catalog

def paragraph11 : List String := ["ההוא", "ינוקא", "דאישתפוך", "חמימיה", "אמר", "להו", "רבא", "נישיילה", "לאימיה", "אי", "צריכא", "נחים", "ליה", "נכרי", "אגב", "אימיה"]
def paragraph12 : List String := ["אמר", "ליה", "רב", "משרשיא", "לרבא", "אימיה", "קא", "אכלה", "תמרי", "א\"ל", "אימור", "תונבא", "בעלמא", "הוא", "דנקט", "לה"]

def words : List String := paragraph11 ++ paragraph12
abbrev gentileMayHeat (motherNeeds forBaby : Bool) : Bool := motherNeeds && (forBaby || motherNeeds)
abbrev showsHealthy (eatsDates mereCraving : Bool) : Bool := eatsDates && !mereCraving

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 3 = ["אמר", "להו", "רבא"]) else
  if p = «rav-mesharshiya» then decide ((words.drop 18).take 3 = ["רב", "משרשיא", "לרבא"]) else
  false

theorem textualCase (n b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 7).take 9 = ["נישיילה", "לאימיה", "אי", "צריכא", "נחים", "ליה", "נכרי", "אגב", "אימיה"]) ∧
    (gentileMayHeat n b = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases b <;> decide

theorem consequence (e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 26).take 6 = ["אימור", "תונבא", "בעלמא", "הוא", "דנקט", "לה"]) ∧
    (showsHealthy e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.HotWaterForTheBabysMother

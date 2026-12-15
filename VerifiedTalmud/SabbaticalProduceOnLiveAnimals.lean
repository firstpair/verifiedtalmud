import VerifiedTalmud.Catalog
/-! 40b:11–12. The first flag marks a live animal, the second Rabbi Meir’s view. The baraita, cited in support of Rabbi Yoḥanan, has Rabbi Meir allow live or slaughtered animals. The Rabbis allow only slaughtered animals, a decree lest one raise flocks from them; Rava then limits the dispute. -/
namespace Talmud.SabbaticalProduceOnLiveAnimals
open Catalog

def paragraph11 : List String := ["תניא", "כוותיה", "דר'", "יוחנן", "אחד", "שביעית", "ואחד", "מעשר", "שני", "מתחללין", "על", "בהמה", "חיה", "ועוף", "בין", "חיין", "בין", "שחוטין", "דברי", "ר'", "מאיר", "וחכמים", "אומרים", "על", "שחוטין", "מתחללין", "על", "חיין", "אין", "מתחללין", "גזירה", "שמא", "יגדל", "מהן", "עדרים"]
def paragraph12 : List String := ["אמר", "רבא", "מחלוקת"]

def words : List String := paragraph11 ++ paragraph12
abbrev redeemable (alive meirView : Bool) : Bool := !alive || meirView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["דר'", "יוחנן"]) else
  if p = «rabbi-meir» then decide ((words.drop 19).take 2 = ["ר'", "מאיר"]) else
  if p = «rava» then decide ((words.drop 36).take 1 = ["רבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 7 = ["בין", "חיין", "בין", "שחוטין", "דברי", "ר'", "מאיר"]) ∧
    (redeemable a true = true ∧ redeemable false false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     (words.drop 35).take 3 = ["אמר", "רבא", "מחלוקת"] ∧
     (words.drop 30).take 5 = ["גזירה", "שמא", "יגדל", "מהן", "עדרים"]) ∧
    (redeemable true false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.SabbaticalProduceOnLiveAnimals

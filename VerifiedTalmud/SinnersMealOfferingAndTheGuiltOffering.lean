import VerifiedTalmud.Catalog
/-! 2b:11–13. A sinner’s meal offering is like a sin offering and is disqualified; a voluntary one is like a guilt offering and is valid. The flags mark a sinner’s offering and removal for its sake. Rabbi Shimon of a baraita is taken as Rabbi Shimon bar Yoḥai. Like a guilt offering it is valid but does not effect acceptance when the handful was not removed for its sake; the flags mark validity and removal for its sake. -/
namespace Talmud.SinnersMealOfferingAndTheGuiltOffering
open Catalog

def paragraph11 : List String := ["ורמי", "דר\"ש", "אדר\"ש", "דתניא", "ר'", "שמעון", "אומר", "קדש", "קדשים", "היא", "כחטאת", "וכאשם", "יש", "מהן", "כחטאת", "ויש", "מהן", "כאשם"]
def paragraph12 : List String := ["מנחת", "חוטא", "הרי", "היא", "כחטאת", "לפיכך", "קמצה", "שלא", "לשמה", "פסולה", "כחטאת", "מנחת", "נדבה", "הרי", "היא", "כאשם", "לפיכך", "קמצה", "שלא", "לשמה", "כשירה"]
def paragraph13 : List String := ["וכאשם", "מה", "אשם", "כשר", "ואינו", "מרצה", "אף", "מנחת", "נדבה", "כשירה", "ואינה", "מרצה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev valid (sinner forItsSake : Bool) : Bool := forItsSake || !sinner
abbrev satisfiesOwner (valid forItsSake : Bool) : Bool := valid && forItsSake

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 2 = ["ר'", "שמעון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 5 = ["מנחת", "חוטא", "הרי", "היא", "כחטאת"]) ∧
    (valid true false = false ∧ valid false false = true ∧ valid s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 48).take 3 = ["כשירה", "ואינה", "מרצה"]) ∧
    (satisfiesOwner true false = false ∧ satisfiesOwner true true = true ∧ satisfiesOwner false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SinnersMealOfferingAndTheGuiltOffering

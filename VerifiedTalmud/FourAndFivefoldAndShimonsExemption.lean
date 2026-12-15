import VerifiedTalmud.Catalog
/-! 70a:9–13. Fivefold for an ox and fourfold for a sheep; the value of the animal is free. The flags mark that the ruling follows Rabbi Shimon and that the slaughter was not fit (the animal found tereifa, or a non-sacred animal slaughtered in the Temple courtyard). Rabbi Shimon exempts in these two; Rabbi Shimon of the mishna is taken as Rabbi Shimon bar Yoḥai. -/
namespace Talmud.FourAndFivefoldAndShimonsExemption
open Catalog

def paragraph9 : List String := ["מתני׳", "גנב", "ע\"פ", "שנים", "וטבח", "ומכר", "על", "פיהם", "או", "על", "פי", "שנים", "אחרים", "משלם", "תשלומי", "ארבעה", "וחמשה"]
def paragraph10 : List String := ["גנב", "ומכר", "בשבת", "גנב", "ומכר", "לע\"ז", "גנב", "וטבח", "ביום", "הכפורים"]
def paragraph11 : List String := ["גנב", "משל", "אביו", "וטבח", "ומכר", "ואח\"כ", "מת", "אביו", "גנב", "וטבח", "ואחר", "כך", "הקדיש", "משלם", "תשלומי", "ארבעה", "וחמשה"]
def paragraph12 : List String := ["גנב", "וטבח", "לרפואה", "או", "לכלבים", "השוחט", "ונמצאת", "טריפה", "השוחט", "חולין", "בעזרה", "משלם", "תשלומי", "ארבעה", "וחמשה"]
def paragraph13 : List String := ["רבי", "שמעון", "פוטר", "בשני", "אלו:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev payment (ox : Bool) (value : Nat) : Nat := (if ox then 5 else 4) * value
abbrev liableFourFive (shimonView improperSlaughter : Bool) : Bool := !(shimonView && improperSlaughter)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 59).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (v : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 4 = ["משלם", "תשלומי", "ארבעה", "וחמשה"]) ∧
    (payment true v = 5 * v ∧ payment false v = 4 * v) := by
  refine ⟨by decide, ?_⟩
  simp [payment]

theorem consequence (s i : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 59).take 4 = ["רבי", "שמעון", "פוטר", "בשני"]) ∧
    (liableFourFive s i = false ↔ s = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

end Talmud.FourAndFivefoldAndShimonsExemption

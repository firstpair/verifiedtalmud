import VerifiedTalmud.Catalog
/-! 106b:18. Model only the use restriction reported by Rabbi Yaakov in Rabbi Meir’s name. No exact expense cap is inferred. Take the stipulation to cover this purchase and public declaration to mean in the presence of the townspeople. -/
namespace Talmud.PurimCollectionAndTheSandalStrap
open Catalog

def words : List String := ["מיתיבי", "מגבת", "פורים", "לפורים", "ואין", "מדקדקין", "בדבר", "ואין", "העני", "רשאי", "ליקח", "מהן", "רצועה", "לסנדלו", "אא\"כ", "התנה", "במעמד", "אנשי", "העיר", "דברי", "רבי", "יעקב", "שאמר", "משום", "ר\"מ", "רשב\"ג"]

abbrev withinPurpose (feast stipulated publicDeclaration : Bool) := feast || (stipulated && publicDeclaration)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-qorshai» then decide ((words.drop 20).take 2 = ["רבי", "יעקב"]) else
  if p = «rabbi-meir» then decide ((words.drop 24).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (s p : Bool) :
    (inPassage «rabbi-yaakov-b-qorshai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 6 = ["מגבת", "פורים", "לפורים", "ואין", "מדקדקין", "בדבר"]) ∧
    (withinPurpose true s p = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (s p : Bool) :
    (inPassage «rabbi-yaakov-b-qorshai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 12 = ["ואין", "העני", "רשאי", "ליקח", "מהן", "רצועה", "לסנדלו", "אא\"כ", "התנה", "במעמד", "אנשי", "העיר"]) ∧
    (withinPurpose false s p = true ↔ s = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

end Talmud.PurimCollectionAndTheSandalStrap

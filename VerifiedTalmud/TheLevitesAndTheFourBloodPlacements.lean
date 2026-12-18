import VerifiedTalmud.Catalog
/-! 89b:1–5. The first flag gives priority to the sin offering, the second to the burnt offering. The baraita distinguishes the blood service from burning the portions. Index placements from one. Ravina appeals to the Levites’ offering and the western reply to finishing what one begins. Both extend priority beyond the first placement. -/
namespace Talmud.TheLevitesAndTheFourBloodPlacements
open Catalog

def paragraph1 : List String := ["גמ׳", "מנא", "הני", "מילי", "דת\"ר", "(במדבר", "ח,", "ח)", "ופר", "שני", "בן", "בקר", "תקח", "לחטאת"]
def paragraph2 : List String := ["אם", "בא", "ללמד", "שהן", "שנים", "הרי", "כבר", "נאמר", "(במדבר", "ח,", "יב)", "ועשה", "את", "האחד", "חטאת", "ואת", "האחד", "עולה", "מה", "ת\"ל", "ופר", "שני", "בן", "בקר", "תקח", "לחטאת", "שיכול", "שיהא", "חטאת", "קודמת", "לכל", "מעשה", "עולה", "ת\"ל", "ופר", "שני", "בן", "בקר", "תקח", "לחטאת"]
def paragraph3 : List String := ["אי", "פר", "שני", "יכול", "תהא", "עולה", "קודמת", "לחטאת", "לכל", "מעשיה", "ת\"ל", "ועשה", "את", "האחד", "חטאת", "ואת", "האחד", "עולה", "הא", "כיצד", "דם", "חטאת", "קודמת", "לדם", "עולה", "מפני", "שמרצה", "איברי", "עולה", "כו'"]
def paragraph4 : List String := ["ואמאי", "מתנה", "קמייתא", "דמכפרה", "תיקדום", "והנך", "לא"]
def paragraph5 : List String := ["אמר", "רבינא", "הכא", "בחטאת", "הלוים", "עסקינן", "ואע\"ג", "דכי", "עולה", "דמי", "קאמר", "רחמנא", "היא", "תיקדים", "במערבא", "אמרי", "הואיל", "והתחיל", "במתנות", "גומר:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev priorities1424 (blood : Bool) := (blood,!blood)
abbrev before1424 (finish : Bool) (i : Nat) := 1 ≤ i ∧ i ≤ if finish then 4 else 1

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 92).take 1 = ["רבינא"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 8).take 6 = ["ופר", "שני", "בן", "בקר", "תקח", "לחטאת"] ∧
     (words.drop 40).take 7 = ["שיכול", "שיהא", "חטאת", "קודמת", "לכל", "מעשה", "עולה"] ∧
     (words.drop 72).take 9 = ["הא", "כיצד", "דם", "חטאת", "קודמת", "לדם", "עולה", "מפני", "שמרצה"]) ∧
    (priorities1424 true = (true,false) ∧ priorities1424 false = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Nat) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 85).take 6 = ["מתנה", "קמייתא", "דמכפרה", "תיקדום", "והנך", "לא"] ∧
     (words.drop 91).take 6 = ["אמר", "רבינא", "הכא", "בחטאת", "הלוים", "עסקינן"] ∧
     (words.drop 107).take 4 = ["הואיל", "והתחיל", "במתנות", "גומר:"]) ∧
    ((before1424 true i ∧ ¬ before1424 false i) ↔ 2 ≤ i ∧ i ≤ 4) := by
  refine ⟨by decide, ?_⟩
  simp [before1424] <;> omega

end Talmud.TheLevitesAndTheFourBloodPlacements

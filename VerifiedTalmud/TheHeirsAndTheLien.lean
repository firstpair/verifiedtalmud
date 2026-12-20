import VerifiedTalmud.Catalog
/-! 104b:14, 104b:15–16, 104b:17. The discussion revises Rav Naḥman’s distinction. Separate the two speakers so a denial of the father’s admission need not imply silence by the son. Test the oral-debt objection in the terms stated here. Without the item, recovery against the inherited land requires a judicially established obligation in the proposed reply. The continuation supplies judgment during the father’s lifetime. Rav Huna son of Rav Yehoshua excludes the fifth on denial of a lien on land, even with the other conditions assumed. -/
namespace Talmud.TheHeirsAndTheLien
open Catalog

def paragraph14 : List String := ["אלא", "מאי", "לא", "הודה", "לא", "הודה", "אביו", "והודה", "בנו"]
def paragraph15 : List String := ["ונחייב", "בנו", "חומש", "אשבועה", "דידיה", "אמרי", "בשאין", "גזילה", "קיימת", "אי", "בשאין", "גזילה", "קיימת", "אפילו", "קרן", "נמי", "לא", "משלם", "לא", "צריכא", "דאיכא", "אחריות"]
def paragraph16 : List String := ["וכי", "איכא", "אחריות", "נכסים", "מאי", "הוי", "מלוה", "על", "פה", "היא", "ומלוה", "על", "פה", "אינו", "גובה", "לא", "מן", "היורשין", "ולא", "מן", "הלקוחות"]
def paragraph17 : List String := ["אמרי"]
def context104bp10 : List String := ["אמר", "רב", "נחמן", "לא", "קשיא", "כאן", "שהודה", "כאן", "שלא", "הודה"]
def context105ap1 : List String := ["בשעמד", "בדין", "אי", "בשעמד", "בדין", "אפילו", "חומש", "נמי", "משלם", "אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "לפי", "שאין", "משלמין", "חומש", "על", "כפירת", "שעבוד", "קרקעות"]
def context104bp12 : List String := ["ועוד", "תניא", "ועדיין", "אני", "אומר", "אימתי", "הוא", "משלם", "קרן", "על", "גזל", "אביו", "בזמן", "שנשבע", "הוא", "ואביו", "אביו", "ולא", "הוא", "הוא", "ולא", "אביו", "לא", "הוא", "ולא", "אביו", "מנין", "ת\"ל", "גזילה", "ועושק", "אבידה", "ופקדון", "יש", "תלמוד"]
def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17

def sonOnly (father son : Bool) := !father && son
def collect (propertyThere land adjudicated : Bool) := propertyThere || (land && adjudicated)
def surcharge (deniedLand otherConditions : Bool) := otherConditions && !deniedLand

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context104bp10.drop 0).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((context105ap1.drop 9).take 6 = ["אמר", "רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem admission (father son : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (context104bp12.drop 32).take 2 = ["יש", "תלמוד"] ∧
     (words.drop 4).take 5 = ["לא", "הודה", "אביו", "והודה", "בנו"]) ∧
    ((sonOnly father son = true ↔ father = false ∧ son = true) ∧ sonOnly false false = false) := by
  refine ⟨by decide, ?_⟩
  cases father <;> cases son <;> decide

theorem oralDebt (land : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 15).take 3 = ["בשאין", "גזילה", "קיימת"] ∧
     (words.drop 29).take 2 = ["דאיכא", "אחריות"] ∧
     (words.drop 41).take 5 = ["ומלוה", "על", "פה", "אינו", "גובה"]) ∧
    (collect false land false = false ∧ (collect false land true = true ↔ land = true)) := by
  refine ⟨by decide, ?_⟩
  cases land <;> decide

theorem answer (conditions : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (context105ap1.drop 0).take 2 = ["בשעמד", "בדין"] ∧
     (words.drop 52).take 1 = ["אמרי"]) ∧
    (collect false true true = true ∧ surcharge true conditions = false ∧ surcharge false conditions = conditions) := by
  refine ⟨by decide, ?_⟩
  cases conditions <;> decide

end Talmud.TheHeirsAndTheLien

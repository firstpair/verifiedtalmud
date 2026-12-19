import VerifiedTalmud.Catalog
/-! 11a:20–21. In one report of Rav Mattana the majority prevails. The possible deterrent to festival slaughter could have led to giving Rabbi Yehoshua’s permission priority. Model this as an override and retain the alternative report. The continuation says the hide is suitable for reclining. A conspicuous preservation measure with no such use could lead from spreading fats to salting them. Isolate that inference. -/
namespace Talmud.DeterrenceAndSpreadingFats
open Catalog

def paragraph20 : List String := ["אלא", "למאן", "דאמר", "אין", "הלכה", "פשיטא", "יחיד", "ורבים", "הלכה", "כרבים", "מהו", "דתימא", "מסתבר", "טעמיה", "דר'", "יהושע", "דאי", "לא", "שרית", "ליה", "ממנע", "ולא", "שחיט", "קא", "משמע", "לן"]
def paragraph21 : List String := ["ומאי", "שנא", "מעור", "לפני", "הדורסן"]

def words : List String := paragraph20 ++ paragraph21
def context11ap19 : List String := ["אמר", "רב", "מתנה", "הלכה", "כר'", "יהושע", "איכא", "דאמרי", "אמר", "רב", "מתנה", "אין", "הלכה", "כר'", "יהושע", "בשלמא", "למאן", "דאמר", "הלכה", "כר'", "יהושע", "אצטריך", "סד\"א", "יחיד", "ורבים", "הלכה", "כרבים", "קמ\"ל", "הלכה", "כיחיד"]
def context11ap20 : List String := ["אלא", "למאן", "דאמר", "אין", "הלכה", "פשיטא", "יחיד", "ורבים", "הלכה", "כרבים", "מהו", "דתימא", "מסתבר", "טעמיה", "דר'", "יהושע", "דאי", "לא", "שרית", "ליה", "ממנע", "ולא", "שחיט", "קא", "משמע", "לן"]
def context11bp1 : List String := ["התם", "לא", "מוכחא", "מלתא", "משום", "דחזי", "למזגא", "עליה", "הכא", "אתי", "למימר", "מאי", "טעמא", "שרו", "לי", "רבנן", "כי", "היכי", "דלא", "לסרח", "מה", "לי", "למשטחינהו", "מה", "לי", "לממלחינהו"]
def depart (priority majorityAllows : Bool) := majorityAllows || priority
def mistake (obviousPreservation alternativeUse : Bool) := obviousPreservation && !alternativeUse
def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((context11ap19.drop 0).take 3 = ["אמר", "רב", "מתנה"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context11ap20.drop 14).take 2 = ["דר'", "יהושע"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-matenah» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 6).take 4 = ["יחיד", "ורבים", "הלכה", "כרבים"] ∧
     (words.drop 12).take 4 = ["מסתבר", "טעמיה", "דר'", "יהושע"] ∧
     (words.drop 20).take 6 = ["ממנע", "ולא", "שחיט", "קא", "משמע", "לן"]) ∧
    (depart true m ≠ depart false m ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (visible : Bool) :
    (inPassage «rav-matenah» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 26).take 5 = ["ומאי", "שנא", "מעור", "לפני", "הדורסן"]) ∧
    (((context11bp1.drop 4).take 4 = ["משום", "דחזי", "למזגא", "עליה"] ∧ (context11bp1.drop 20).take 6 = ["מה", "לי", "למשטחינהו", "מה", "לי", "לממלחינהו"]) ∧ (mistake visible false ≠ mistake visible true ↔ visible = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases visible <;> decide

end Talmud.DeterrenceAndSpreadingFats

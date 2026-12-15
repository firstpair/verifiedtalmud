import VerifiedTalmud.Catalog
/-! 32b:6–8. Track only the restriction for one immersed that day at the Levite camp, as Rabbi Yohanan reads the account of Jehoshaphat. For the separate partial-entry question, grant the extension of the existing permission in the reply. Both general views then escape this objection. -/
namespace Talmud.TheNewCourtyardAndTheSourceOfRestriction
open Catalog

def paragraph6 : List String := ["ורבי", "יוחנן", "אמר", "דבר", "תורה", "אפי'", "עשה", "אין", "בו", "שנאמר", "(דברי", "הימים", "ב", "כ,", "ה)", "ויעמד", "יהושפט", "בקהל", "יהודה", "וירושלם", "בבית", "ה'", "לפני", "החצר", "החדשה", "מאי", "חצר", "החדשה", "אמר", "ר'", "יוחנן", "שחידשו", "בה", "דברים", "(הרבה)", "ואמרו", "טבול", "יום", "אל", "יכנס", "למחנה", "לויה"]
def paragraph7 : List String := ["ואי", "אמרת", "ביאה", "במקצת", "שמה", "ביאה", "היכי", "מעייל", "ידיה", "בבהונות", "אידי", "ואידי", "עשה", "שיש", "בו", "כרת", "הוא"]
def paragraph8 : List String := ["א\"ל", "מטונך", "שאני", "מצורע", "הואיל", "והותר", "לצרעתו", "הותר", "לקיריו"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev barred (includeDecree immersedToday : Bool) := includeDecree && immersedToday
abbrev objection (partialCounts exceptionApplies : Bool) := partialCounts && !exceptionApplies

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["ורבי", "יוחנן"]) else
  if p = «yehoshafat» then decide ((words.drop 16).take 1 = ["יהושפט"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «yehoshafat» = true ∧
     (words.drop 0).take 9 = ["ורבי", "יוחנן", "אמר", "דבר", "תורה", "אפי'", "עשה", "אין", "בו"] ∧
     (words.drop 15).take 5 = ["ויעמד", "יהושפט", "בקהל", "יהודה", "וירושלם"] ∧
     (words.drop 36).take 6 = ["טבול", "יום", "אל", "יכנס", "למחנה", "לויה"]) ∧
    (barred true i ≠ barred false i ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «yehoshafat» = true ∧
     (words.drop 42).take 10 = ["ואי", "אמרת", "ביאה", "במקצת", "שמה", "ביאה", "היכי", "מעייל", "ידיה", "בבהונות"] ∧
     (words.drop 61).take 7 = ["שאני", "מצורע", "הואיל", "והותר", "לצרעתו", "הותר", "לקיריו"]) ∧
    (objection p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheNewCourtyardAndTheSourceOfRestriction

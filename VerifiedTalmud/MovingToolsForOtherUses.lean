import VerifiedTalmud.Catalog
/-! 122b:4, 122b:5–6, 122b:18. Separate the vessel door’s prepared status from Rava’s further concern about fastening. Here the latter affects only reassembly. Rav Yehuda requires an implement ordinarily set aside for permitted use. Rabba objects with a shovel or fork, neither designated for the child. Assume a permitted immediate use. Restrict the comparison to the rule for use of the tool itself. Holding the unusual ordinary use fixed, the wider reading still needs that purpose. -/
namespace Talmud.MovingToolsForOtherUses
open Catalog

def paragraph4 : List String := ["מתני׳", "כל", "הכלים", "ניטלין", "בשבת", "ודלתותיהן", "עמהן", "אע\"פ", "שנתפרקו", "(בשבת)", "שאינן", "דומין", "לדלתות", "הבית", "לפי", "שאינן", "מן", "המוכן"]
def paragraph5 : List String := ["נוטל", "אדם", "קורנס", "לפצע", "בו", "את", "האגוזין", "קרדום", "לחתוך", "בו", "את", "הדבילה", "מגירה", "לגור", "בה", "את", "הגבינה", "מגריפה", "לגרוף", "בה", "את", "הגרוגרות"]
def paragraph6 : List String := ["את", "הרחת", "ואת", "המלגז", "לתת", "עליו", "לקטן", "את", "הכוש", "ואת", "הכרכר", "לתחוב", "בו", "מחט", "של", "יד", "ליטול", "בו", "את", "הקוץ", "ושל", "סקאים", "לפתוח", "בו", "את", "הדלת"]
def paragraph18 : List String := ["קסבר"]
def context122bp14 : List String := ["א\"ל", "רבא", "[שתי", "תשובות", "בדבר]", "חדא", "דנוטלין", "קתני", "ועוד", "מאי", "אבל", "לא", "מחזירין", "אלא", "אמר", "רבא", "קסבר", "אין", "בנין", "בכלים", "ואין", "סתירה", "בכלים", "וגזירה", "שמא", "יתקע:"]
def context122bp15 : List String := ["נוטל", "אדם", "קורנס", "כו':", "אמר", "רב", "יהודה", "קורנס", "של", "אגוזין", "לפצע", "בו", "את", "האגוזין", "אבל", "של", "נפחין", "לא"]
def context122bp17 : List String := ["א\"ל", "רבה", "אלא", "מעתה", "סיפא", "דקתני", "ואת", "הרחת", "ואת", "המלגז", "לתת", "עליו", "לקטן", "רחת", "ומלגז", "מי", "מייחדי", "ליה", "לקטן", "אלא", "אמר", "רבה", "קורנס", "של", "נפחין", "לפצע", "בו", "האגוזין"]
def context123ap1 : List String := ["דבר", "שמלאכתו", "לאיסור", "לצורך", "גופו", "מותר"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph18

def tool (broad ordinary useNow : Bool) := useNow && (broad || ordinary)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context122bp14.drop 13).take 3 = ["אלא", "אמר", "רבא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context122bp15.drop 4).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rabbah-b-nachmani» then decide ((context122bp17.drop 19).take 3 = ["אלא", "אמר", "רבה"]) else
  false

theorem doorAndReassembly (v risk : Bool) :
    (inPassage «rava» = true ∧
     (context122bp14.drop 23).take 3 = ["וגזירה", "שמא", "יתקע:"] ∧
     (words.drop 5).take 2 = ["ודלתותיהן", "עמהן"] ∧
     (words.drop 10).take 4 = ["שאינן", "דומין", "לדלתות", "הבית"]) ∧
    ((v && !(v && !risk)) = true ↔ v = true ∧ risk = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases risk <;> decide

theorem unusualUse (o : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (context122bp17.drop 13).take 6 = ["רחת", "ומלגז", "מי", "מייחדי", "ליה", "לקטן"] ∧
     (words.drop 18).take 7 = ["נוטל", "אדם", "קורנס", "לפצע", "בו", "את", "האגוזין"] ∧
     (words.drop 40).take 7 = ["את", "הרחת", "ואת", "המלגז", "לתת", "עליו", "לקטן"]) ∧
    (tool true o true ≠ tool false o true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem qualifyingPurpose (u : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (context123ap1.drop 0).take 6 = ["דבר", "שמלאכתו", "לאיסור", "לצורך", "גופו", "מותר"] ∧
     (words.drop 66).take 1 = ["קסבר"]) ∧
    (tool true false u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.MovingToolsForOtherUses

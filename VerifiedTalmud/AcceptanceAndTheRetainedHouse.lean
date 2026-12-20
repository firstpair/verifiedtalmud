import VerifiedTalmud.Catalog
/-! 69b:7, 69b:8–9, 69b:13–14. Restrict to the first two clauses of the cited teaching. A single transgression remains within the initial invitation to return. Put aside the specific exclusions until the final clause. In Rav Ashi’s argument the two specified acts, an idolatrous libation and public Sabbath desecration, have equal force for this test. They change the preliminary rule only where general abandonment was absent. Test independent relinquishment against a reading that automatically includes the house with the courtyard. The stated asymmetry is possible only on the independent reading. -/
namespace Talmud.AcceptanceAndTheRetainedHouse
open Catalog

def paragraph7 : List String := ["הא", "גופא", "קשיא", "אמרת", "מכם", "ולא", "כולכם", "להוציא", "את", "המומר", "והדר", "תני", "מקבלין", "קרבנות", "מפושעי", "ישראל", "הא", "לא", "קשיא", "רישא", "במומר", "לכל", "התורה", "כולה", "מציעתא", "במומר", "לדבר", "אחד"]
def paragraph8 : List String := ["אימא", "סיפא", "חוץ", "מן", "המומר", "והמנסך", "יין", "האי", "מומר", "היכי", "דמי", "אי", "מומר", "לכל", "התורה", "היינו", "רישא", "אי", "לדבר", "אחד", "קשיא", "מציעתא"]
def paragraph9 : List String := ["אלא", "לאו", "הכי", "קאמר", "חוץ", "מן", "המומר", "לנסך", "ולחלל", "שבתות", "בפרהסיא", "אלמא", "ע\"ז", "ושבת", "כי", "הדדי", "נינהו", "שמע", "מינה:"]
def paragraph13 : List String := ["גמ׳", "ביתו", "הוא", "דאסור", "הא", "חצירו", "שריא"]
def paragraph14 : List String := ["היכי", "דמי", "אי", "דבטיל", "ביתו", "אמאי", "אסור", "אי", "דלא", "בטיל", "חצירו", "אמאי", "שריא", "הכא", "במאי", "עסקינן", "כגון", "שביטל", "רשות", "חצירו", "ולא", "ביטל", "רשות", "ביתו", "וקא", "סברי", "רבנן", "המבטל", "רשות", "חצירו", "רשות", "ביתו", "לא", "ביטל", "דדייר", "איניש", "בבית", "בלא", "חצר"]
def context69bp4 : List String := ["רב", "אשי", "אמר", "האי", "תנא", "הוא", "דחמירא", "עליה", "שבת", "כע\"ז"]
def context69bp6 : List String := ["מן", "הבהמה", "להביא", "בני", "אדם", "הדומין", "לבהמה", "מכאן", "אמרו", "מקבלין", "קרבנות", "מפושעי", "ישראל", "כדי", "שיחזרו", "בתשובה", "חוץ", "מן", "המומר", "והמנסך", "יין", "והמחלל", "שבתות", "בפרהסיא"]
def context69bp10 : List String := ["מתני׳", "אנשי", "חצר", "ששכח", "אחד", "מהן", "ולא", "עירב", "ביתו", "אסור", "מלהכניס", "ומלהוציא", "לו", "ולהם", "ושלהם", "מותרין", "לו", "ולהם", "נתנו", "לו", "רשותן", "הוא", "מותר", "והן", "אסורין"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph13 ++ paragraph14

def initial (allMatters : Bool) := !allMatters
def accepted (allMatters wine publicSabbath : Bool) := initial allMatters && !(wine || publicSabbath)
def relinquished (court house : Bool) := (court,house)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context69bp4.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem firstDistinction (a : Bool) :
    ((context69bp6.drop 9).take 7 = ["מקבלין", "קרבנות", "מפושעי", "ישראל", "כדי", "שיחזרו", "בתשובה"] ∧
     (words.drop 3).take 4 = ["אמרת", "מכם", "ולא", "כולכם"] ∧
     (words.drop 19).take 9 = ["רישא", "במומר", "לכל", "התורה", "כולה", "מציעתא", "במומר", "לדבר", "אחד"]) ∧
    ((initial a = true ↔ a = false) ∧ accepted a false false = initial a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem exceptions (a w s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (context69bp6.drop 9).take 7 = ["מקבלין", "קרבנות", "מפושעי", "ישראל", "כדי", "שיחזרו", "בתשובה"] ∧
     (words.drop 39).take 11 = ["אי", "מומר", "לכל", "התורה", "היינו", "רישא", "אי", "לדבר", "אחד", "קשיא", "מציעתא"] ∧
     (words.drop 54).take 7 = ["חוץ", "מן", "המומר", "לנסך", "ולחלל", "שבתות", "בפרהסיא"]) ∧
    ((accepted a w s ≠ initial a ↔ a = false ∧ (w = true ∨ s = true)) ∧ accepted a w s = accepted a s w) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases w <;> cases s <;> decide

theorem house (c h : Bool) :
    ((context69bp10.drop 8).take 6 = ["ביתו", "אסור", "מלהכניס", "ומלהוציא", "לו", "ולהם"] ∧
     (words.drop 70).take 6 = ["ביתו", "הוא", "דאסור", "הא", "חצירו", "שריא"] ∧
     (words.drop 93).take 7 = ["שביטל", "רשות", "חצירו", "ולא", "ביטל", "רשות", "ביתו"] ∧
     (words.drop 110).take 5 = ["דדייר", "איניש", "בבית", "בלא", "חצר"]) ∧
    ((relinquished c h = (true,false) ↔ c = true ∧ h = false) ∧ relinquished c (h || c) ≠ (true,false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> decide

end Talmud.AcceptanceAndTheRetainedHouse

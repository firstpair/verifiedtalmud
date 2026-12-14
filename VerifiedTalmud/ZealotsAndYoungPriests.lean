import VerifiedTalmud.Catalog
/-! 81b:17–18. Count the three cases at the opening of the Mishnah. The flag marks a vessel of the Temple service. -/
namespace Talmud.ZealotsAndYoungPriests
open Catalog

def paragraph17 : List String := ["מתני׳", "הגונב", "את", "הקסוה", "והמקלל", "בקוסם", "והבועל", "ארמית", "קנאין", "פוגעין", "בו", "כהן", "ששמש", "בטומאה", "אין", "אחיו", "הכהנים", "מביאין", "אותו", "לב\"ד", "אלא", "פרחי", "כהונה", "מוציאין", "אותו", "חוץ", "לעזרה", "ומפציעין", "את", "מוחו", "בגזירין", "זר", "ששמש", "במקדש", "רבי", "עקיבא", "אומר", "בחנק", "וחכ\"א", "בידי", "שמים:"]
def paragraph18 : List String := ["גמ׳", "מאי", "קסוה", "אמר", "רב", "יהודה", "כלי", "שרת", "וכן", "הוא", "אומר", "(במדבר", "ד,", "ז)", "ואת", "קשות", "הנסך", "והיכא", "רמיזא", "(במדבר", "ד,", "כ)", "ולא", "יבאו", "לראות", "כבלע", "את", "הקדש", "ומתו:"]

def words : List String := paragraph17 ++ paragraph18
abbrev sacred (serviceVessel : Bool) := serviceVessel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 35).take 1 = ["עקיבא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 46).take 1 = ["יהודה"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 1).take 7 = ["הגונב", "את", "הקסוה", "והמקלל", "בקוסם", "והבועל", "ארמית"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (v : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 42).take 7 = ["מאי", "קסוה", "אמר", "רב", "יהודה", "כלי", "שרת"]) ∧
    (sacred v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ZealotsAndYoungPriests

import VerifiedTalmud.Catalog
/-! 151a:2–3. A true flag means one is permitted to speak of the matter on Shabbat, as in the mutual guarding that Shmuel permits. The rule ties waiting to the permission to speak. This model has no other factor. -/
namespace Talmud.GuardingAcrossLimits
open Catalog

def paragraph2 : List String := ["לעולם", "אסיפא", "קאי", "ואבא", "שאול", "אהא", "קאי", "דאמר", "רב", "יהודה", "אמר", "שמואל", "מותר", "לאדם", "לומר", "לחבירו", "שמור", "לי", "פירות", "שבתחומך", "ואני", "אשמור", "לך", "פירות", "שבתחומי", "וקאמר", "אבא", "שאול", "לת\"ק", "מי", "לא", "מודית", "דמותר", "אדם", "לומר", "לחבירו", "שמור", "לי", "פירות", "שבתחומך", "ואני", "אשמור", "לך", "פירות", "שבתחומי"]
def paragraph3 : List String := ["ואימא", "כל", "שאני", "זכאי", "באמירתו", "רשאי", "אני", "להחשיך", "עליו", "כלל", "לאתויי", "מאי", "לאתויי", "הא", "דת\"ר", "אין", "מחשיכין", "על", "התחום", "להביא", "בהמה", "היתה", "עומדת", "חוץ", "לתחום", "קורא", "לה", "והיא", "באה", "כלל", "אמר", "אבא", "שאול", "כל", "שאני", "זכאי", "באמירתו", "רשאי", "אני", "להחשיך", "עליו"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayWait (maySay : Bool) := maySay

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 26).take 2 = ["אבא", "שאול"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 11).take 1 = ["שמואל"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abba-shaul» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 9 = ["שמור", "לי", "פירות", "שבתחומך", "ואני", "אשמור", "לך", "פירות", "שבתחומי"]) ∧
    (mayWait a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «abba-shaul» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 46).take 8 = ["כל", "שאני", "זכאי", "באמירתו", "רשאי", "אני", "להחשיך", "עליו"]) ∧
    (mayWait a ≠ mayWait b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.GuardingAcrossLimits

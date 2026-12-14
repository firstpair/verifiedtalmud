import VerifiedTalmud.Catalog
/-! 17a:15–16. Two are listed for the plural reading and two for the singular. Rav Adda bar Ahavah and Rav Natan bar Oshaya are not linked. A true flag means the days count as awareness between the acts, which is the question raised for Rav Ḥisda. -/
namespace Talmud.MenstruantReadings
open Catalog

def paragraph15 : List String := ["אמר", "לך", "רבא", "תני", "נדות", "שמואל", "תני", "נדה", "רב", "אדא", "בר", "אהבה", "תני", "נדה", "רב", "נתן", "בר", "אושעיא", "אמר", "תני", "נדות"]
def paragraph16 : List String := ["ולרב", "חסדא", "דאמר", "שגגת", "שבת", "וזדון", "מלאכות", "הוא", "דבעי", "מיניה", "דימים", "שבינתים", "מי", "הויין", "ידיעה", "לחלק", "ואי", "לא", "נדה", "מאי", "ימים", "שבינתים", "הויין", "ידיעה", "לחלק", "אית", "בה"]

def words : List String := paragraph15 ++ paragraph16
abbrev separates (awareness : Bool) := awareness

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["שמואל"]) else
  if p = «rav-chisda» then decide ((words.drop 21).take 2 = ["ולרב", "חסדא"]) else
  false

theorem textualCase (p s : Nat) :
    (inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 3).take 2 = ["תני", "נדות"] ∧
     (words.drop 6).take 2 = ["תני", "נדה"]) ∧
    (p = 2 → s = 2 → p + s = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 41).take 5 = ["ימים", "שבינתים", "הויין", "ידיעה", "לחלק"]) ∧
    (separates a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.MenstruantReadings

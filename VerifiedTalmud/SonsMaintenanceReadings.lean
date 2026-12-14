import VerifiedTalmud.Catalog
/-! 49b:2–3. A true flag selects the reading attributed to Rabbi Yehuda, a false flag the one attributed to Rabbi Yoḥanan ben Beroka. Both deny an enforceable duty. They agree exactly when the same reading is chosen. -/
namespace Talmud.SonsMaintenanceReadings
open Catalog

def paragraph2 : List String := ["ואיבעית", "אימא", "ר'", "יהודה", "והכי", "קאמר", "האב", "אינו", "חייב", "במזונות", "בתו", "וכל", "שכן", "לבנו", "הא", "מצוה", "בבנו", "איכא", "וקל", "וחומר", "לבנות", "והא", "דקתני", "בתו", "הא", "קא", "משמע", "לן", "דאפילו", "בתו", "חובה", "ליכא"]
def paragraph3 : List String := ["ואיבעית", "אימא", "ר'", "יוחנן", "בן", "ברוקא", "והכי", "קאמר", "אינו", "חייב", "במזונות", "בתו", "והוא", "הדין", "לבנו", "והוא", "הדין", "דאפילו", "מצוה", "נמי", "ליכא", "ואיידי", "דבנות", "לאחר", "מיתת", "אביהן", "חובה", "תנא", "נמי", "אינו", "חייב"]

def words : List String := paragraph2 ++ paragraph3
abbrev mitzvah (yehudaReading : Bool) := yehudaReading

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 1 = ["יהודה"]) else
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 35).take 3 = ["יוחנן", "בן", "ברוקא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 14).take 4 = ["הא", "מצוה", "בבנו", "איכא"]) ∧
    (mitzvah r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 49).take 4 = ["דאפילו", "מצוה", "נמי", "ליכא"]) ∧
    (mitzvah a ≠ mitzvah b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SonsMaintenanceReadings

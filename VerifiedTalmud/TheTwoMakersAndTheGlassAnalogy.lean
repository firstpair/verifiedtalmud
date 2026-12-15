import VerifiedTalmud.Catalog
/-! 91a:1–2. Treat the ranking and transfer from harder to easier as premises of the daughter’s argument. The school of Rabbi Yishmael supplies an additional comparison. Without that premise the observation and denial are logically compatible. -/
namespace Talmud.TheTwoMakersAndTheGlassAnalogy
open Catalog

def paragraph1 : List String := ["אמרה", "ליה", "ברתיה", "שבקיה", "ואנא", "מהדרנא", "ליה", "שני", "יוצרים", "יש", "בעירנו", "אחד", "יוצר", "מן", "המים", "ואחד", "יוצר", "מן", "הטיט", "איזה", "מהן", "משובח", "א\"ל", "זה", "שיוצר", "מן", "המים", "א\"ל", "מן", "המים", "צר", "מן", "הטיט", "לא", "כל", "שכן"]
def paragraph2 : List String := ["דבי", "ר'", "ישמעאל", "תנא", "ק\"ו", "מכלי", "זכוכית", "מה", "כלי", "זכוכית", "שעמלן", "ברוח", "בשר", "ודם", "נשברו", "יש", "להן", "תקנה", "בשר", "ודם", "שברוחו", "של", "הקב\"ה", "על", "אחת", "כמה", "וכמה"]

def words : List String := paragraph1 ++ paragraph2
abbrev transfer64 (hard easier : Bool) := hard = true → easier = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 38).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (clay : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 11).take 8 = ["אחד", "יוצר", "מן", "המים", "ואחד", "יוצר", "מן", "הטיט"] ∧
     (words.drop 28).take 8 = ["מן", "המים", "צר", "מן", "הטיט", "לא", "כל", "שכן"]) ∧
    (transfer64 true clay → clay = true) := by
  refine ⟨by decide, ?_⟩
  cases clay <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 43).take 11 = ["מה", "כלי", "זכוכית", "שעמלן", "ברוח", "בשר", "ודם", "נשברו", "יש", "להן", "תקנה"] ∧
     (words.drop 54).take 9 = ["בשר", "ודם", "שברוחו", "של", "הקב\"ה", "על", "אחת", "כמה", "וכמה"]) ∧
    (¬ transfer64 true false ∧ transfer64 true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoMakersAndTheGlassAnalogy

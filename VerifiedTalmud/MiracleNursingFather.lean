import VerifiedTalmud.Catalog
/-! 53b:17–19. A true flag marks Rav Yosef’s speaker position. The same event receives opposite evaluations. The flags record a miracle occurring and food being created. -/
namespace Talmud.MiracleNursingFather
open Catalog

def paragraph17 : List String := ["ת\"ר", "מעשה", "באחד", "שמתה", "אשתו", "והניחה", "בן", "לינק", "ולא", "היה", "לו", "שכר", "מניקה", "ליתן", "ונעשה", "לו", "נס", "ונפתחו", "לו", "דדין", "כשני", "דדי", "אשה", "והניק", "את", "בנו"]
def paragraph18 : List String := ["אמר", "רב", "יוסף", "בא", "וראה", "כמה", "גדול", "אדם", "זה", "שנעשה", "לו", "נס", "כזה", "א\"ל", "אביי", "אדרבה", "כמה", "גרוע", "אדם", "זה", "שנשתנו", "לו", "סדרי", "בראשית"]
def paragraph19 : List String := ["אמר", "רב", "יהודה", "בא", "וראה", "כמה", "קשים", "מזונותיו", "של", "אדם", "שנשתנו", "עליו", "סדרי", "בראשית", "אמר", "רב", "נחמן", "תדע", "דמתרחיש", "ניסא", "ולא", "אברו", "מזוני:"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev praised (yosef : Bool) := yosef
abbrev observed (miracle food : Bool) := miracle && !food

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 28).take 1 = ["יוסף"]) else
  if p = «abaye» then decide ((words.drop 40).take 1 = ["אביי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 50).take 4 = ["אמר", "רב", "יהודה", "בא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 66).take 1 = ["נחמן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 31).take 4 = ["כמה", "גדול", "אדם", "זה"] ∧
     (words.drop 42).take 4 = ["כמה", "גרוע", "אדם", "זה"]) ∧
    (praised a ≠ praised b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (m f : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 68).take 5 = ["דמתרחיש", "ניסא", "ולא", "אברו", "מזוני:"]) ∧
    (observed m f = true ↔ m = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

end Talmud.MiracleNursingFather

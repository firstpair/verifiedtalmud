import VerifiedTalmud.Catalog
/-! 42b:9. Take Rabba’s explanation of Rav Ḥisda as a necessary condition. Under Abaye’s fixed premise of permission, only assigning this hazard to the uncommon class contradicts the condition. Represent the new jars and low houses by their local frequencies. The reply about sparks settles the middle example independently of the two qualifications. -/
namespace Talmud.SparksAndCommonHazards
open Catalog

def words : List String := ["איתיביה", "נותנין", "כלי", "תחת", "הנר", "לקבל", "ניצוצות", "ניצוצות", "נמי", "שכיחי"]
def context42bp7 : List String := ["גמ׳", "אמר", "רב", "חסדא", "אע\"פ", "שאמרו", "אין", "נותנין", "כלי", "תחת", "תרנגולת", "לקבל", "ביצתה", "אבל", "כופה", "עליה", "כלי", "שלא", "תשבר", "אמר", "רבה", "מ\"ט", "דרב", "חסדא", "קסבר", "תרנגולת", "עשויה", "להטיל", "ביצתה", "באשפה", "ואינה", "עשויה", "להטיל", "ביצתה", "במקום", "מדרון", "והצלה", "מצויה", "התירו", "והצלה", "שאינה", "מצויה", "לא", "התירו"]
def context42bp8 : List String := ["איתיבי", "אביי", "והצלה", "שאינה", "מצויה", "לא", "התירו", "והתניא", "נשברה", "לו", "חבית", "של", "טבל", "בראש", "גגו", "מביא", "כלי", "ומניח", "תחתיה", "בגולפי", "חדתי", "דשכיחי", "דפקעי"]
def context43ap1 : List String := ["איתיביה", "כופין", "קערה", "על", "הנר", "שלא", "יאחז", "בקורה", "בבתי", "גחיני", "דשכיח", "בהו", "דליקה"]


def objections (jars sparks low : Bool) :=
  ((!jars) || (!sparks) || (!low))

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context42bp7.drop 1).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rabbah-b-nachmani» then decide ((context42bp7.drop 19).take 2 = ["אמר", "רבה"]) else
  if p = «abaye» then decide ((context42bp8.drop 0).take 2 = ["איתיבי", "אביי"]) else
  false

theorem commonSparks (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (context42bp7.drop 36).take 8 = ["והצלה", "מצויה", "התירו", "והצלה", "שאינה", "מצויה", "לא", "התירו"] ∧
     (words.drop 1).take 6 = ["נותנין", "כלי", "תחת", "הנר", "לקבל", "ניצוצות"]) ∧
    (objections true s true = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem localConditions (j l : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (context42bp8.drop 19).take 4 = ["בגולפי", "חדתי", "דשכיחי", "דפקעי"] ∧
     (context43ap1.drop 8).take 5 = ["בבתי", "גחיני", "דשכיח", "בהו", "דליקה"] ∧
     (words.drop 7).take 3 = ["ניצוצות", "נמי", "שכיחי"]) ∧
    (objections j true l = false ↔ j = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases l <;> decide

end Talmud.SparksAndCommonHazards

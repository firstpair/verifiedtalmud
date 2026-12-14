import VerifiedTalmud.Catalog
/-! 14a:12–13. Rav Yosef reports two periods of Rabbi Ḥiyya’s life. A true flag marks his old age. The preceding paragraph records Shmuel’s ruling of impurity and the practice of the study hall in a separate case. This theorem compares only the two periods reported for Rabbi Ḥiyya. -/
namespace Talmud.HiyyaLateReversal
open Catalog

def paragraph12 : List String := ["איתמר", "נמי", "אמר", "שמואל", "טמאה", "נדה", "וכן", "מורין", "בי", "מדרשא", "טמאה", "נדה"]
def paragraph13 : List String := ["אתמר", "בדקה", "בעד", "שאינו", "בדוק", "לה", "והניחתו", "בקופסא", "ולמחר", "מצאה", "עליו", "דם", "א\"ר", "יוסף", "כל", "ימיו", "של", "ר'", "חייא", "טימא", "ולעת", "זקנתו", "טיהר"]

def words : List String := paragraph12 ++ paragraph13
abbrev declaredImpure (oldAge : Bool) := !oldAge

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["שמואל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 25).take 1 = ["יוסף"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 30).take 1 = ["חייא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 26).take 9 = ["כל", "ימיו", "של", "ר'", "חייא", "טימא", "ולעת", "זקנתו", "טיהר"]) ∧
    (declaredImpure o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (a b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 2).take 4 = ["אמר", "שמואל", "טמאה", "נדה"] ∧
     (words.drop 6).take 4 = ["וכן", "מורין", "בי", "מדרשא"]) ∧
    (declaredImpure a ≠ declaredImpure b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HiyyaLateReversal

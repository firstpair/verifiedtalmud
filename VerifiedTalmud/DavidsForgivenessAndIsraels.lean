import VerifiedTalmud.Catalog
/-! 30a:8. Keep the two explanations separate. The personal forgiveness assigned to David does not assign Israel’s Yom Kippur explanation to him. Only his name distinguishes the two flags in this personal index. A hit on the individual forgiveness entry determines both the named person and the personal rather than collective clause. -/
namespace Talmud.DavidsForgivenessAndIsraels
open Catalog

def words : List String := ["והיינו", "דכתי'", "(מלכים", "א", "ח,", "סו)", "ביום", "השמיני", "שלח", "את", "העם", "ויברכו", "את", "המלך", "וילכו", "לאהליהם", "שמחים", "וטובי", "לב", "על", "כל", "הטובה", "אשר", "עשה", "ה'", "לדוד", "עבדו", "ולישראל", "עמו", "וילכו", "לאהליהם", "שמצאו", "נשותיהן", "בטהרה", "שמחים", "שנהנו", "מזיו", "השכינה", "וטובי", "לב", "שנתעברו", "נשותיהן", "של", "כל", "אחד", "ואחד", "וילדה", "זכר", "על", "כל", "הטובה", "אשר", "עשה", "ה'", "לדוד", "עבדו", "(ולישראל", "עמו.", "לדוד", "עבדו)", "שמחל", "לו", "על", "אותו", "עון", "ולישראל", "עמו", "דאחיל", "להו", "עון", "דיום", "הכפורים"]

def applies (p : Person) (national : Bool) := decide (p = «king-david») && !national

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 25).take 1 = ["לדוד"]) else
  false

theorem textualCase (p : Person) :
    (inPassage «king-david» = true ∧
     (words.drop 58).take 7 = ["לדוד", "עבדו)", "שמחל", "לו", "על", "אותו", "עון"] ∧
     (words.drop 65).take 7 = ["ולישראל", "עמו", "דאחיל", "להו", "עון", "דיום", "הכפורים"]) ∧
    (applies p false ≠ applies p true ↔ p = «king-david») := by
  refine ⟨by decide, ?_⟩
  simp [applies]

theorem consequence (p : Person) (n : Bool) :
    (inPassage «king-david» = true ∧
     (words.drop 25).take 4 = ["לדוד", "עבדו", "ולישראל", "עמו"] ∧
     (words.drop 60).take 5 = ["שמחל", "לו", "על", "אותו", "עון"]) ∧
    (applies p n = true ↔ p = «king-david» ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  simp [applies]

end Talmud.DavidsForgivenessAndIsraels

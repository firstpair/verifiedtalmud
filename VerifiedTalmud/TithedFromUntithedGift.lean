import VerifiedTalmud.Catalog
/-! 54b:10–11. The first flag marks Rabbi Meir’s view, the second produce given while still untithed. Rabbi Meir holds that second tithe belongs to the Most High, so it cannot be given as a gift; the Gemara concludes the mishna follows Rabbi Yehuda. The flags are as before. He gave it while the produce was untithed, and holds that gifts not yet separated are as if not separated. -/
namespace Talmud.TithedFromUntithedGift
open Catalog

def paragraph10 : List String := ["וכר'", "יהודה", "במעשר", "מי", "לא", "תנן", "והתנן", "הפודה", "מעשר", "שני", "שלו", "מוסיף", "עליו", "חמישיתו", "בין", "משלו", "בין", "שניתן", "לו", "במתנה", "מני", "אילימא", "ר\"מ", "היא", "מי", "מצי", "יהיב", "ליה", "במתנה", "והאמר", "מעשר", "ממון", "גבוה", "הוא", "אלא", "לאו", "ר'", "יהודה"]
def paragraph11 : List String := ["לא", "לעולם", "ר\"מ", "והכא", "במאי", "עסקינן", "כגון", "דיהיב", "ניהליה", "בטיבליה", "וקסבר", "מתנות", "שלא", "הורמו", "כמי", "שלא", "הורמו", "דמיין"]

def words : List String := paragraph10 ++ paragraph11
abbrev canGiftTithe (meirView untithed : Bool) := !meirView || untithed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 21).take 2 = ["אילימא", "ר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 34).take 4 = ["אלא", "לאו", "ר'", "יהודה"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 5 = ["והאמר", "מעשר", "ממון", "גבוה", "הוא"]) ∧
    (canGiftTithe true false = false ∧ canGiftTithe false u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 44).take 4 = ["כגון", "דיהיב", "ניהליה", "בטיבליה"]) ∧
    (canGiftTithe true true = true ∧ canGiftTithe m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TithedFromUntithedGift

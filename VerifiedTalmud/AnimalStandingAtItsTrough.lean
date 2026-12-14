import VerifiedTalmud.Catalog
/-! 107b:5–7. The flags record that the animal still stands at its trough and that the bailee misappropriated it before his oath; Rabbi Zeira asks whether misappropriation would change this. The flags record the first oath, a false claim of loss, and the second, a false claim of theft. Rabbi Asi in Rabbi Yoḥanan’s name exempts him once the first oath was taken. -/
namespace Talmud.AnimalStandingAtItsTrough
open Catalog

def paragraph5 : List String := ["אמר", "להו", "ר'", "חייא", "בר", "אבא", "הכי", "א\"ר", "יוחנן", "בעומדת", "על", "אבוסה", "שנו", "א\"ל", "ר'", "זירא", "לר'", "חייא", "בר", "אבא", "דוקא", "בעומדת", "על", "אבוסה", "קאמר", "אבל", "שלח", "בה", "יד", "קנה", "ושבועה", "לא", "מהניא", "ביה", "כלום", "או", "דלמא", "אפי'", "עומדת", "על", "אבוסה", "קאמר"]
def paragraph6 : List String := ["א\"ל", "זו", "לא", "שמעתי", "כיוצא", "בה", "שמעתי", "דא\"ר", "אסי", "א\"ר", "יוחנן", "הטוען", "טענת", "אבד", "ונשבע", "וחזר", "וטען", "טענת", "גנב", "ונשבע", "ובאו", "עדים", "פטור", "מ\"ט", "לאו", "משום", "דקנה", "בשבועה", "ראשונה"]
def paragraph7 : List String := ["א\"ל", "לא", "הואיל", "ויצא", "ידי", "בעלים", "בשבועה", "ראשונה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev liableDouble (atTrough misappropriated : Bool) := atTrough && !misappropriated
abbrev liableAfter (firstOath secondOath : Bool) := secondOath && !firstOath

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 0).take 6 = ["אמר", "להו", "ר'", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 3 = ["הכי", "א\"ר", "יוחנן"]) else
  if p = «rav-zera» then decide ((words.drop 13).take 3 = ["א\"ל", "ר'", "זירא"]) else
  if p = «rabbi-assi» then decide ((words.drop 49).take 2 = ["דא\"ר", "אסי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 9).take 4 = ["בעומדת", "על", "אבוסה", "שנו"]) ∧
    (liableDouble t false = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 53).take 9 = ["הטוען", "טענת", "אבד", "ונשבע", "וחזר", "וטען", "טענת", "גנב", "ונשבע"]) ∧
    (liableAfter true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AnimalStandingAtItsTrough

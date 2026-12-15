import VerifiedTalmud.Catalog
/-! 86a:4–6. The first flag marks olives that reached a third of growth, the second soaked olives. Anpikanon is oil of olives that did not reach a third, unfit. The flag marks the view that blemish applies only to animals. On that view there are no lashes; the question stands unresolved. The English renders בעי רבה as “Rava asks”. -/
namespace Talmud.AnpikanonAndUnfitOil
open Catalog

def paragraph4 : List String := ["תניא", "(נמי", "הכי)", "רבי", "יהודה", "אומר", "אנפקנון", "שמן", "זית", "שלא", "הביא", "שליש", "למה", "סכין", "אותו", "שמשיר", "את", "השיער", "ומעדן", "את", "הבשר:"]
def paragraph5 : List String := ["אין", "מביאין", "מן", "הגרגרין", "שנשרו", "במים", "תנו", "רבנן", "שמן", "זית", "כבוש", "שלוק", "שרוי", "ושל", "שמרים", "ושל", "ריח", "רע", "לא", "יביא", "ואם", "הביא", "פסול"]
def paragraph6 : List String := ["בעי", "רבה", "הקדישו", "מהו", "שילקה", "עליו", "משום", "בעל", "מום", "כיון", "דפסול", "כבעל", "מום", "דמי", "או", "דלמא", "אין", "בעל", "מום", "אלא", "בבהמה", "תיקו:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev fitOil (thirdGrown soaked : Bool) : Bool := thirdGrown && !soaked
abbrev lashesAsBlemished (onlyAnimals : Bool) : Bool := !onlyAnimals

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 44).take 2 = ["בעי", "רבה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 6).take 6 = ["אנפקנון", "שמן", "זית", "שלא", "הביא", "שליש"]) ∧
    (fitOil false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 53).take 13 = ["כיון", "דפסול", "כבעל", "מום", "דמי", "או", "דלמא", "אין", "בעל", "מום", "אלא", "בבהמה", "תיקו:"]) ∧
    (lashesAsBlemished true = false ∧ lashesAsBlemished false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnpikanonAndUnfitOil

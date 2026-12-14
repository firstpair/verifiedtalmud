import VerifiedTalmud.Catalog
/-! 13a:4–6. Compare only the named pair. Both accept return to the ancestral land. Rabbi Meir also includes ancestral standing. Among the represented views only Rabbi Meir endorses restoration to the ancestral position. -/
namespace Talmud.MeirRestorationToOffice
open Catalog

def paragraph4 : List String := ["חוזר", "לשררה", "שהיה", "בה", "כו':", "תנו", "רבנן", "(ויקרא", "כה,", "מא)", "ושב", "אל", "משפחתו", "ואל", "אחוזת", "אבותיו", "ישוב", "למשפחתו", "הוא", "שב", "ואינו", "שב", "למה", "שהחזיקו", "אבותיו", "דברי", "ר\"י", "ר\"מ", "אומר", "אף", "הוא", "שב", "למה", "שהחזיקו", "אבותיו", "אל", "אחוזת", "אבותיו", "כאבותיו"]
def paragraph5 : List String := ["וכן", "בגולה", "כשהוא", "אומר", "ישוב", "לרבות", "את", "הרוצח"]
def paragraph6 : List String := ["מאי", "וכן", "בגולה", "כדתניא", "(במדבר", "לה,", "כח)", "ישוב", "הרוצח", "אל", "ארץ", "אחוזתו", "לארץ", "אחוזתו", "הוא", "שב", "ואינו", "שב", "למה", "שהחזיקו", "אבותיו", "דברי", "רבי", "יהודה", "ר\"מ", "אומר", "אף", "הוא", "שב", "למה", "שהחזיקו", "אבותיו", "גמר", "שיבה", "שיבה", "מהתם:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
def restored (p : Person) (office : Bool) : Prop := (p = «rabbi-meir» ∨ p = «rabbi-yehudah-b-ilai») ∧ (office = false ∨ p = «rabbi-meir»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 27).take 1 = ["ר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 70).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 68).take 11 = ["דברי", "רבי", "יהודה", "ר\"מ", "אומר", "אף", "הוא", "שב", "למה", "שהחזיקו", "אבותיו"]) ∧
    (restored «rabbi-meir» false ∧ restored «rabbi-yehudah-b-ilai» false ∧ restored «rabbi-meir» true ∧ ¬ restored «rabbi-yehudah-b-ilai» true) := by
  refine ⟨by decide, ?_⟩
  unfold restored
  decide

theorem consequence (p : Person) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 79).take 4 = ["גמר", "שיבה", "שיבה", "מהתם:"]) ∧
    (restored p true ↔ p = «rabbi-meir») := by
  refine ⟨by decide, ?_⟩
  simp [restored]
  exact Or.inl

end Talmud.MeirRestorationToOffice

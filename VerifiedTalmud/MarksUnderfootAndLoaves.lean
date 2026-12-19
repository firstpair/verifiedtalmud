import VerifiedTalmud.Catalog
/-! 23a:1, 23a:6, 23a:10. For Rabba take height to prevent trampling. A tall bundle retains its mark even where low bundles are vulnerable. Grant accidental marks and ordinary passage over food. Then only willingness to rely on a vulnerable mark distinguishes the proposed positions. Fix rejection of trampled marks instead. Whether people walk over food now matters, prompting Rav Zevid’s objection in Rava’s name from private loaves. -/
namespace Talmud.MarksUnderfootAndLoaves
open Catalog

def paragraph1 : List String := ["דמדרסא", "ברשות", "היחיד", "נוטל", "ומכריז", "דלא", "מדרסא", "והאלומות", "בין", "ברשות", "הרבים", "ובין", "ברה\"י", "נוטל", "ומכריז", "כיון", "דגביהן", "לא", "מדרסא"]
def paragraph6 : List String := ["סברוה", "דכולי", "עלמא", "סימן", "הבא", "מאיליו", "הוי", "סימן", "ומעבירין", "על", "האוכלין", "מאי", "לאו", "בסימן", "העשוי", "לידרס", "קא", "מיפלגי", "מר", "סבר", "לא", "הוי", "סימן", "ומר", "סבר", "הוי", "סימן"]
def paragraph10 : List String := ["איכא", "דאמרי", "סברוה", "דכ\"ע", "סימן", "הבא", "מאיליו", "הוי", "סימן", "וסימן", "העשוי", "לידרס", "לא", "הוי", "סימן", "מאי", "לאו", "במעבירין", "על", "האוכלין", "קא", "מיפלגי", "דמר", "סבר", "מעבירין", "ומר", "סבר", "אין", "מעבירין"]

def words : List String := paragraph1 ++ paragraph6 ++ paragraph10
def context22bp16 : List String := ["רבה", "מתרץ", "לטעמיה", "בסימן", "כריכות", "ברשות", "הרבים", "הרי", "אלו", "שלו", "משום"]
def context23ap5 : List String := ["לימא", "כתנאי", "ר\"י", "אומר", "כל", "דבר", "שיש", "בו", "שינוי", "חייב", "להכריז", "כיצד", "מצא", "עיגול", "ובתוכו", "חרס", "ככר", "ובתוכו", "מעות", "מכלל", "דתנא", "קמא", "סבר", "הרי", "אלו", "שלו"]
def context23ap11 : List String := ["אמר", "רב", "זביד", "משמיה", "דרבא", "אי", "ס\"ד", "סבר", "ת\"ק", "סימן", "העשוי", "לידרס", "לא", "הוי", "סימן", "ומעבירין", "על", "האוכלין", "ככרות", "של", "בעל", "הבית", "ברה\"ר", "אמאי", "מכריז"]
def remains (publicWay high : Bool) := !publicWay || high
def valid (trampled acceptRisk : Bool) := !trampled || acceptRisk
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context22bp16.drop 0).take 3 = ["רבה", "מתרץ", "לטעמיה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context23ap5.drop 2).take 7 = ["ר\"י", "אומר", "כל", "דבר", "שיש", "בו", "שינוי"]) else
  if p = «rav-zevid» then decide ((context23ap11.drop 0).take 3 = ["אמר", "רב", "זביד"]) else
  if p = «rava» then decide ((context23ap11.drop 3).take 2 = ["משמיה", "דרבא"]) else
  false

theorem sheaves (road : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 5).take 2 = ["דלא", "מדרסא"] ∧
     (words.drop 15).take 4 = ["כיון", "דגביהן", "לא", "מדרסא"]) ∧
    (remains road true = true ∧ remains road false = !road) := by
  refine ⟨by decide, ?_⟩
  cases road <;> decide

theorem firstProposal (rely : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 32).take 5 = ["בסימן", "העשוי", "לידרס", "קא", "מיפלגי"]) ∧
    (valid true rely = rely) := by
  refine ⟨by decide, ?_⟩
  cases rely <;> decide

theorem secondProposal (walksOver : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rava» = true ∧
     (words.drop 63).take 5 = ["במעבירין", "על", "האוכלין", "קא", "מיפלגי"]) ∧
    (valid walksOver false = !walksOver) := by
  refine ⟨by decide, ?_⟩
  cases walksOver <;> decide

end Talmud.MarksUnderfootAndLoaves

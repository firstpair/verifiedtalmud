import VerifiedTalmud.Catalog
/-! 37b:5–7. A true flag selects Rabbi Yehuda and a false flag the first tanna. Rabbi Yoḥanan’s position is defended as a tannaitic dispute. All now exempt pan-baked dough. The dispute concerns dough baked again in an oven, which only the first tanna calls bread. -/
namespace Talmud.PanBakedDough
open Catalog

def paragraph5 : List String := ["קתני", "מיהת", "וחכמים", "אומרים", "אחד", "זה", "ואחד", "זה", "שעשאן", "באילפס", "פטור", "בתנור", "חייב", "תיובתא", "דר'", "יוחנן", "אמר", "לך", "ר'", "יוחנן", "תנאי", "היא", "דתניא", "יכול", "יהא", "מעיסה", "וחלוטה", "חייבין", "בחלה", "ת\"ל", "לחם"]
def paragraph6 : List String := ["ר'", "יהודה", "אומר", "אין", "לחם", "אלא", "האפוי", "בתנור", "ר'", "יהודה", "היינו", "תנא", "קמא", "אלא", "לאו", "מעשה", "אילפס", "איכא", "בינייהו", "תנא", "קמא", "סבר", "מעשה", "אילפס", "חייבין", "ור'", "יהודה", "סבר", "מעשה", "אילפס", "פטורין"]
def paragraph7 : List String := ["לא", "דכולי", "עלמא", "מעשה", "אילפס", "פטורין", "והכא", "כגון", "שחזר", "ואפאו", "בתנור", "קא", "מיפלגי", "דתנא", "קמא", "סבר", "כיון", "שחזר", "ואפאו", "בתנור", "לחם", "קרינן", "ביה", "ור'", "יהודה", "סבר", "אין", "לחם", "אלא", "האפוי", "בתנור", "מעיקרא", "וכיון", "דמעיקרא", "לאו", "בתנור", "אפייה", "לאו", "לחם", "הוא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev liableFirst (yehuda : Bool) := !yehuda
abbrev liableSecond (yehuda rebaked : Bool) := !yehuda && rebaked

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 32).take 1 = ["יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 50).take 6 = ["תנא", "קמא", "סבר", "מעשה", "אילפס", "חייבין"] ∧
     (words.drop 58).take 4 = ["סבר", "מעשה", "אילפס", "פטורין"]) ∧
    (liableFirst y = true ↔ y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 63).take 5 = ["דכולי", "עלמא", "מעשה", "אילפס", "פטורין"] ∧
     (words.drop 78).take 7 = ["כיון", "שחזר", "ואפאו", "בתנור", "לחם", "קרינן", "ביה"]) ∧
    (liableSecond y r = true ↔ y = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases r <;> decide

end Talmud.PanBakedDough

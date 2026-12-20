import VerifiedTalmud.Catalog
/-! 18a:16. The preceding baraita and next discussion associate Rabbi Shimon with both restrictions. With each trigger considered independently, a later sale escapes these two bars only when neither earlier event occurred. Rabbi Akiva relates the expression to the garment of designation. Rabbi Eliezer relates it to the father’s earlier sale. As separate textual grounds the tests diverge exactly when one trigger is present. -/
namespace Talmud.GarmentOrBreachInBevigdo
open Catalog

def words : List String := ["ובפלוגתא", "דהני", "תנאי", "דתניא", "(שמות", "כא,", "ח)", "בבגדו", "בה"]
def context18bp1 : List String := ["כיון", "שפירש", "טליתו", "עליה", "שוב", "אין", "רשאי", "למוכרה", "דברי", "ר\"ע", "ר\"א", "אומר", "בבגדו", "בה", "כיון", "שבגד", "בה", "שוב", "אין", "רשאי", "למוכרה"]
def context18ap15 : List String := ["ה\"נ", "הדר", "אזיל", "ומזבין", "לה", "הא", "קתני", "אינה", "נמכרת", "ונשנית", "ומני", "ר\"ש", "היא", "דתניא", "מוכר", "אדם", "את", "בתו", "לאישות", "ושונה", "לשפחות", "ושונה", "לאישות", "אחר", "שפחות", "אבל", "לא", "לשפחות", "אחר", "אישות", "רש\"א", "כשם", "שאין", "אדם", "מוכר", "את", "בתו", "לשפחות", "אחר", "אישות", "כך", "אין", "אדם", "מוכר", "את", "בתו", "לשפחות", "אחר", "שפחות"]
def context18bp2 : List String := ["במאי", "קמיפלגי", "ר\"א", "סבר", "יש", "אם", "למסורת", "ור\"ע", "סבר", "יש", "אם", "למקרא", "ור\"ש", "סבר", "יש", "אם", "למקרא", "ולמסורת:"]


def blocked (readGarment readBreach designation pastSale : Bool) :=
  (readGarment && designation) || (readBreach && pastSale)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context18bp1.drop 8).take 2 = ["דברי", "ר\"ע"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context18bp1.drop 10).take 4 = ["ר\"א", "אומר", "בבגדו", "בה"]) else
  if p = «shimon-bar-yochai» then decide ((context18ap15.drop 11).take 2 = ["ר\"ש", "היא"]) else
  false

theorem both (d s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context18bp2.drop 12).take 6 = ["ור\"ש", "סבר", "יש", "אם", "למקרא", "ולמסורת:"] ∧
     (words.drop 0).take 3 = ["ובפלוגתא", "דהני", "תנאי"]) ∧
    (blocked true true d s = false ↔ d = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

theorem separation (d s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context18bp1.drop 0).take 4 = ["כיון", "שפירש", "טליתו", "עליה"] ∧
     (context18bp1.drop 14).take 7 = ["כיון", "שבגד", "בה", "שוב", "אין", "רשאי", "למוכרה"] ∧
     (words.drop 7).take 2 = ["בבגדו", "בה"]) ∧
    (blocked true false d s ≠ blocked false true d s ↔ d ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

end Talmud.GarmentOrBreachInBevigdo

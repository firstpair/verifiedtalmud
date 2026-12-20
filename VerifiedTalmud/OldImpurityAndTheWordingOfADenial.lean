import VerifiedTalmud.Catalog
/-! 12a:13. The question continues on the next side. With time for effective immersion, denial of continuing impurity can be reconciled with witnesses to the earlier condition. In Ravina’s answer a denial of having become impure is stronger than a denial of remaining impure. The possible answers diverge only if the condition once held and was subsequently removed. -/
namespace Talmud.OldImpurityAndTheWordingOfADenial
open Catalog

def words : List String := ["במאי", "עסקינן", "אילימא"]
def context12ap11 : List String := ["יכול", "אפילו", "שנים", "מכחישין", "א\"ר", "מאיר", "אם", "הביאוהו", "שנים", "לידי", "מיתה", "חמורה", "לא", "יביאוהו", "לידי", "קרבן", "הקל", "ר'", "יהודה", "אומר", "נאמן", "אדם", "על", "עצמו", "יותר", "ממאה", "איש"]
def context12ap12 : List String := ["ומודים", "חכמים", "לר\"י", "בחלבין", "ובביאת", "מקדש", "אבל", "בטומאה", "לא", "מודו", "לי'"]
def context12bp1 : List String := ["בטומאה", "ישנה", "מאי", "שנא", "חלבין", "וביאת", "מקדש", "דמודו", "ליה", "דאם", "רצה", "יאמר", "מזיד", "הייתי", "טומאה", "ישנה", "נמי", "מתרץ", "דיבוריה", "דאם", "רצה", "יאמר", "לא", "עמדתי", "בטומאתי", "אלא", "טבלתי"]
def context12bp2 : List String := ["אמר", "רבינא", "לעולם", "בטומאה", "ישנה", "וכגון", "דאמרי", "ליה", "עדים", "אכלת", "קדשים", "בטומאת", "הגוף", "והוא", "אמר", "להון", "לא", "נטמאתי", "דהכא", "לא", "מתריץ", "דיבוריה", "דליכא", "למימר", "לא", "עמדתי", "בטומאה", "אבל", "טבלתי"]


def denialFits (deniesEvent formerlyImpure immersed : Bool) :=
  !formerlyImpure || (!deniesEvent && immersed)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context12ap11.drop 18).take 9 = ["יהודה", "אומר", "נאמן", "אדם", "על", "עצמו", "יותר", "ממאה", "איש"]) else
  false

theorem qualification (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context12ap12.drop 6).take 4 = ["אבל", "בטומאה", "לא", "מודו"] ∧
     (context12bp1.drop 22).take 5 = ["לא", "עמדתי", "בטומאתי", "אלא", "טבלתי"] ∧
     (words.drop 0).take 2 = ["במאי", "עסקינן"]) ∧
    (denialFits false true i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem exactWords (f i : Bool) :
    ((context12bp1.drop 22).take 5 = ["לא", "עמדתי", "בטומאתי", "אלא", "טבלתי"] ∧
     (context12bp2.drop 0).take 5 = ["אמר", "רבינא", "לעולם", "בטומאה", "ישנה"] ∧
     (context12bp2.drop 13).take 5 = ["והוא", "אמר", "להון", "לא", "נטמאתי"] ∧
     (words.drop 2).take 1 = ["אילימא"]) ∧
    (denialFits true f i ≠ denialFits false f i ↔ f = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases i <;> decide

end Talmud.OldImpurityAndTheWordingOfADenial

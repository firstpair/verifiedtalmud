import VerifiedTalmud.Catalog
/-! 7b:14–15. Two acts are ordered: the request for one’s needs and the prayer. Rabbi Eliezer puts the request first, reading “a prayer of the poor” as a pouring out of his complaint. Rabbi Yehoshua puts the prayer first and the requests after it, so the two Tannaim give opposite orders. -/
namespace Talmud.NeedsBeforeOrAfterPrayer
open Catalog

def paragraph14 : List String := ["דתניא", "ר'", "אליעזר", "אומר", "שואל", "אדם", "צרכיו", "ואחר", "כך", "יתפלל", "שנאמר", "(תהלים", "קב,", "א)", "תפלה", "לעני", "כי", "יעטוף", "ולפני", "ה'", "ישפוך", "שיחו", "וגו'", "אין", "שיחה", "אלא", "תפלה", "שנאמר", "(בראשית", "כד,", "סג)", "ויצא", "יצחק", "לשוח", "בשדה"]
def paragraph15 : List String := ["ר'", "יהושע", "אומר", "יתפלל", "ואח\"כ", "ישאל", "צרכיו", "שנאמר", "(תהלים", "קמב,", "ג)", "אשפוך", "לפניו", "שיחי", "צרתי", "לפניו", "אגיד"]

def words : List String := paragraph14 ++ paragraph15
abbrev needsPosition (followsEliezer : Bool) : Nat := if followsEliezer then 1 else 2
abbrev acts : Nat := 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 3 = ["ר'", "אליעזר", "אומר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 35).take 3 = ["ר'", "יהושע", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 4).take 6 = ["שואל", "אדם", "צרכיו", "ואחר", "כך", "יתפלל"]) ∧
    (needsPosition true = 1 ∧ needsPosition true < acts) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 38).take 4 = ["יתפלל", "ואח\"כ", "ישאל", "צרכיו"]) ∧
    (needsPosition false = acts ∧ needsPosition true + 1 = needsPosition false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NeedsBeforeOrAfterPrayer

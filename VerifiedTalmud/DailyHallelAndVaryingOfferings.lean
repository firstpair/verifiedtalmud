import VerifiedTalmud.Catalog
/-! 10a:14. In Rabbi Yoḥanan’s report from Rabbi Shimon ben Yehotzadak, compare eight to one in the land and nine to two abroad. The same difference survives adding the extra day. For these two festivals in the land alone, a change of offerings accounts for full Hallel on the remaining days of Sukkot. The next question extends beyond this pair. -/
namespace Talmud.DailyHallelAndVaryingOfferings
open Catalog

def words : List String := ["מאי", "שנא", "בחג", "דאמרי'", "כל", "יומא", "ומאי", "שנא", "בפסח", "דלא", "אמרינן"]
def context10ap13 : List String := ["דאמר", "רבי", "יוחנן", "משום", "רבי", "שמעון", "בן", "יהוצדק", "שמונה", "עשר", "ימים", "שהיחיד", "גומר", "בהן", "את", "ההלל", "שמונה", "ימי", "החג", "ושמונה", "ימי", "חנוכה", "ויום", "טוב", "הראשון", "של", "פסח", "ויום", "טוב", "(הראשון)", "של", "עצרת", "ובגולה", "עשרים", "ואחד", "תשעה", "ימי", "החג", "ושמונה", "ימי", "חנוכה", "ושני", "ימים", "טובים", "של", "פסח", "ושני", "ימים", "טובים", "של", "עצרת"]
def context10bp1 : List String := ["כל", "יומא", "דחג", "חלוקין", "בקרבנותיהן", "דפסח", "אין", "חלוקין", "בקרבנותיהן"]


def complete (varies first : Bool) := varies || first
def days (abroad sukkot : Bool) : Nat := (if sukkot then 8 else 1) + (if abroad then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context10ap13.drop 0).take 3 = ["דאמר", "רבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-yehotsadak» then decide ((context10ap13.drop 3).take 5 = ["משום", "רבי", "שמעון", "בן", "יהוצדק"]) else
  false

theorem counts (abroad : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 0).take 6 = ["מאי", "שנא", "בחג", "דאמרי'", "כל", "יומא"]) ∧
    (days abroad true = days abroad false + 7) := by
  refine ⟨by decide, ?_⟩
  cases abroad <;> decide

theorem offerings (first : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (context10bp1.drop 0).take 9 = ["כל", "יומא", "דחג", "חלוקין", "בקרבנותיהן", "דפסח", "אין", "חלוקין", "בקרבנותיהן"] ∧
     (words.drop 6).take 5 = ["ומאי", "שנא", "בפסח", "דלא", "אמרינן"]) ∧
    (complete true first ≠ complete false first ↔ first = false) := by
  refine ⟨by decide, ?_⟩
  cases first <;> decide

end Talmud.DailyHallelAndVaryingOfferings

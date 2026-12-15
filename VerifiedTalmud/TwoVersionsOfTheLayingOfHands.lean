import VerifiedTalmud.Catalog
/-! 20a:10–11. The first flag selects Rabbi Yosei son of Rabbi Yehuda’s version, the second asks about the laying of hands itself (otherwise slaughter immediately after it). For Rabbi Yosei (ben Ḥalafta) the laying itself is agreed and only the immediate slaughter is disputed. Same flags. In the second baraita immediate slaughter is agreed and the laying of hands on obligatory peace offerings is the dispute; the mishna follows this tanna. -/
namespace Talmud.TwoVersionsOfTheLayingOfHands
open Catalog

def paragraph10 : List String := ["וסברי", "בית", "שמאי", "שלמי", "חובה", "לא", "בעו", "סמיכה", "והתניא", "אמר", "רבי", "יוסי", "לא", "נחלקו", "בית", "שמאי", "ובית", "הלל", "על", "הסמיכה", "עצמה", "שצריך", "על", "מה", "נחלקו", "על", "תכף", "לסמיכה", "שחיטה", "שבית", "שמאי", "אומרים", "אינו", "צריך", "ובית", "הלל", "אומרים", "צריך"]
def paragraph11 : List String := ["הוא", "דאמר", "כי", "האי", "תנא", "דתניא", "אמר", "רבי", "יוסי", "בר'", "יהודה", "לא", "נחלקו", "בית", "שמאי", "ובית", "הלל", "על", "תכף", "לסמיכה", "שחיטה", "שצריך", "על", "מה", "נחלקו", "על", "הסמיכה", "עצמה", "שבית", "שמאי", "אומרים", "אינו", "צריך", "ובית", "הלל", "אומרים", "צריך:"]

def words : List String := paragraph10 ++ paragraph11
abbrev disputed (laterVersion layingItself : Bool) : Bool := if laterVersion then layingItself else !layingItself

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 10).take 2 = ["רבי", "יוסי"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 45).take 4 = ["רבי", "יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 12).take 10 = ["לא", "נחלקו", "בית", "שמאי", "ובית", "הלל", "על", "הסמיכה", "עצמה", "שצריך"]) ∧
    (disputed false v = !v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 49).take 11 = ["לא", "נחלקו", "בית", "שמאי", "ובית", "הלל", "על", "תכף", "לסמיכה", "שחיטה", "שצריך"]) ∧
    (disputed true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TwoVersionsOfTheLayingOfHands

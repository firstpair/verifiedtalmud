import VerifiedTalmud.Catalog
/-! 46b:10–13. Rabbi Yehuda (the Tanna Rabbi Yehuda bar Ilai) requires either circumcision or immersion. For a man already circumcised before the court, the immersion does not change his status, so it does not count as establishing a person on Shabbat. Rabbi Yosei (the Tanna Rabbi Yosei ben Ḥalafta) requires both acts, so even after a circumcision before the court the immersion completes the conversion and may not be done on Shabbat; whatever converts by his rule also converts by Rabbi Yehuda’s. -/
namespace Talmud.ImmersingAConvertOnShabbat
open Catalog

def paragraph10 : List String := ["אמר", "מר", "לפיכך", "מטבילין", "גר", "בשבת", "פשיטא", "כיון", "דא\"ר", "יהודה", "בחדא", "סגיא", "היכא", "דמל", "לפנינו", "מטבילין", "מאי", "לפיכך"]
def paragraph11 : List String := ["מהו", "דתימא", "לרבי", "יהודה", "טבילה", "עיקר", "וטבילה", "בשבת", "לא", "דקא", "מתקן", "גברא", "קמ\"ל", "דר'", "יהודה", "או", "הא", "או", "הא", "בעי"]
def paragraph12 : List String := ["ר'", "יוסי", "אומר", "אין", "מטבילין", "פשיטא", "דכיון", "דאמר", "רבי", "יוסי", "תרתי", "בעינן", "תקוני", "גברא", "בשבת", "לא", "מתקנינן"]
def paragraph13 : List String := ["מהו", "דתימא", "לר'", "יוסי", "מילה", "עיקר", "והתם", "הוא", "דלא", "הואי", "מילה", "בפנינו", "אבל", "היכא", "דהויא", "מילה", "בפנינו", "אימא", "ליטבל", "זה", "בשבתא", "קמ\"ל", "דרבי", "יוסי", "תרתי", "בעי"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev yehudaConvert (circumcised immersed : Bool) : Bool := circumcised || immersed
abbrev yoseiConvert (circumcised immersed : Bool) : Bool := circumcised && immersed
abbrev immersionChangesStatus (rule : Bool → Bool → Bool) (circumcised : Bool) : Bool := rule circumcised true && !rule circumcised false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 20).take 2 = ["לרבי", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 77).take 2 = ["דרבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 33).take 5 = ["או", "הא", "או", "הא", "בעי"]) ∧
    (immersionChangesStatus yehudaConvert true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 77).take 4 = ["דרבי", "יוסי", "תרתי", "בעי"]) ∧
    (immersionChangesStatus yoseiConvert true = true ∧ ∀ c i : Bool, yoseiConvert c i = true → yehudaConvert c i = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImmersingAConvertOnShabbat

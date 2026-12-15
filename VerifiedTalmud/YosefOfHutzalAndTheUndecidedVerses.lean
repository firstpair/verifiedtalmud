import VerifiedTalmud.Catalog
/-! 52a:8–10. Rabbi Yoḥanan reports the dilemma of Yosef of Hutzal (whom the catalog identifies with Isi ben Yehuda): whether “to set there” attaches to the partition or to the inner House, two possible readings. Isi ben Yehuda says there are five verses in the Torah whose syntax cannot be decided; the Gemara asks how he could then doubt this verse, which is not among them. -/
namespace Talmud.YosefOfHutzalAndTheUndecidedVerses
open Catalog

def paragraph8 : List String := ["והיינו", "דאמר", "רבי", "יוחנן", "בעי", "יוסף", "איש", "הוצל", "(מלכים", "א", "ו,", "יט)", "ודביר", "בתוך", "הבית", "מפנימה", "הכין", "לתתן", "שם", "את", "ארון", "ברית", "ה'", "איבעיא", "להו", "היכי", "קאמר", "קרא"]
def paragraph9 : List String := ["ודביר", "בתוך", "הבית", "מפנימה", "הכין", "לתתן", "שם", "או", "דילמא", "הכי", "קאמר", "ודביר", "בתוך", "הבית", "מפנימה"]
def paragraph10 : List String := ["ומי", "מספקא", "ליה", "והתניא", "איסי", "בן", "יהודה", "אומר", "חמש", "מקראות", "בתורה", "אין", "להן", "הכרע"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev undecidedTorahVerses : Nat := 5
abbrev readings (undecided : Bool) : Nat := if undecided then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «issi-b-yehudah» then decide ((words.drop 47).take 1 = ["איסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «issi-b-yehudah» = true ∧
     (words.drop 4).take 4 = ["בעי", "יוסף", "איש", "הוצל"]) ∧
    (readings true = 2 ∧ readings false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «issi-b-yehudah» = true ∧
     (words.drop 47).take 10 = ["איסי", "בן", "יהודה", "אומר", "חמש", "מקראות", "בתורה", "אין", "להן", "הכרע"]) ∧
    (undecidedTorahVerses = 5 ∧ undecidedTorahVerses > readings true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YosefOfHutzalAndTheUndecidedVerses

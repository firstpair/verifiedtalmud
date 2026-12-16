import VerifiedTalmud.Catalog
/-! 8a:8–9. The proposed reading pairs Rabbi Elazar’s case with Rabbi Eliezer’s. The competing reading takes the plural generically. Preserve the different spellings and their order. The conclusion contrasts the singular woman in the neighboring testimony with the plural minors here. The generic plural for women was only a suggested alternative. -/
namespace Talmud.ThePluralMinorsAndTheSingularWoman
open Catalog

def paragraph8 : List String := ["מאי", "קטנות", "לאו", "חדא", "דר'", "אלעזר", "וחד", "דר'", "אליעזר", "לא", "מאי", "קטנות", "קטנות", "דעלמא"]
def paragraph9 : List String := ["אי", "הכי", "גבי", "אשה", "נמי", "נתני", "נשים", "ונימא", "נשים", "דעלמא", "אלא", "מדהכא", "קתני", "אשה", "והכא", "קתני", "קטנות", "ש\"מ", "דוקא", "קתני", "ש\"מ"]

def words : List String := paragraph8 ++ paragraph9
abbrev names181 := (paragraph8.drop 3).take 6
abbrev comparison181 := (paragraph9.drop 10).take 7

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 5).take 1 = ["אלעזר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 1 = ["אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 6 = ["חדא", "דר'", "אלעזר", "וחד", "דר'", "אליעזר"] ∧
     (words.drop 12).take 2 = ["קטנות", "דעלמא"]) ∧
    (names181 = ["חדא","דר'","אלעזר","וחד","דר'","אליעזר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 24).take 11 = ["אלא", "מדהכא", "קתני", "אשה", "והכא", "קתני", "קטנות", "ש\"מ", "דוקא", "קתני", "ש\"מ"]) ∧
    (comparison181 = ["אלא","מדהכא","קתני","אשה","והכא","קתני","קטנות"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThePluralMinorsAndTheSingularWoman

import VerifiedTalmud.Catalog
/-! 85b:15–17. The first flag marks a clause missing from Rava’s wording, the second a wording that lists every clause. Rava did not state all the clauses, so an omission proves nothing. The first flag marks Rabbi Yosei’s view, the second a dated document. For him the date shows when the document takes effect; the phrase is written to exclude his view. Rabbi Yosei is the tanna Rabbi Yosei ben Ḥalafta. -/
namespace Talmud.FromThisDayAgainstRabbiYosei
open Catalog

def paragraph15 : List String := ["תא", "שמע", "דאתקין", "רבא", "בגיטי", "איך", "פלניא", "בר", "פלניא", "פטר", "ותריך", "ית", "פלוניתא", "אינתתיה", "דהות", "אינתתיה", "מן", "קדם", "דנא", "מיומא", "דנן", "ולעלם", "ואילו", "ודן", "לא", "קאמר"]
def paragraph16 : List String := ["ולטעמיך", "כולהו", "מי", "קאמר", "אלא", "בעינן", "הכא", "נמי", "בעינן:"]
def paragraph17 : List String := ["מיומא", "דנן", "לאפוקי", "מדרבי", "יוסי", "דאמר", "זמנו", "של", "שטר", "מוכיח", "עליו"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev provesOmission (omitted listedAll : Bool) : Bool := omitted && listedAll
abbrev needsFromToday (yoseiView dated : Bool) : Bool := !(yoseiView && dated)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 2 = ["דאתקין", "רבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 38).take 2 = ["מדרבי", "יוסי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 26).take 4 = ["ולטעמיך", "כולהו", "מי", "קאמר"]) ∧
    (provesOmission o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 37).take 9 = ["לאפוקי", "מדרבי", "יוסי", "דאמר", "זמנו", "של", "שטר", "מוכיח", "עליו"]) ∧
    (needsFromToday true true = false ∧ needsFromToday false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FromThisDayAgainstRabbiYosei

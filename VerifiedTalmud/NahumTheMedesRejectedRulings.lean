import VerifiedTalmud.Catalog
/-! 7b:9–11. The first flag says a named Tanna is cited for the view, the second that his ruling is the same as Naḥum’s. Ben Beteira permits all horses without distinguishing male and female, so his ruling is not Naḥum’s, and the Sages’ “let the matter be forgotten” stands. Ben Beteira is left unnamed because the catalog has several men of that name. Rabbi Eliezer also says dill is tithed as seed, vegetable and pod, but the Gemara answers that he speaks of garden dill, a different case; only a supporter with the same ruling would save Naḥum’s view. -/
namespace Talmud.NahumTheMedesRejectedRulings
open Catalog

def paragraph9 : List String := ["תניא", "אידך", "נחום", "המדי", "אומר", "מוכרין", "להן", "סוס", "זכר", "וזקן", "במלחמה", "אמרו", "לו", "נשתקע", "הדבר", "ולא", "נאמר"]
def paragraph10 : List String := ["והאיכא", "בן", "בתירא", "דקאי", "כוותיה", "דתנן", "בן", "בתירא", "מתיר", "בסוס", "בן", "בתירא", "לא", "מפליג", "בין", "זכרים", "לנקבות", "איהו", "מדקא", "מפליג", "בין", "זכרים", "לנקבות", "כרבנן", "סבירא", "ליה", "ולרבנן", "נשתקע", "הדבר", "ולא", "נאמר"]
def paragraph11 : List String := ["תניא", "נחום", "המדי", "אומר", "השבת", "מתעשר", "זרע", "וירק", "וזירין", "אמרו", "לו", "נשתקע", "הדבר", "ולא", "נאמר", "והאיכא", "ר\"א", "דקאי", "כוותיה", "דתנן", "ר'", "אליעזר", "אומר", "השבת", "מתעשרת", "זרע", "וירק", "וזירין", "התם", "בדגנוניתא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev rejectedOutright (namedSupporter sameRuling : Bool) : Bool := !(namedSupporter && sameRuling)

def inPassage (p : Person) : Bool :=
  if p = «nahum-hamedi» then decide ((words.drop 2).take 4 = ["נחום", "המדי", "אומר", "מוכרין"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 68).take 4 = ["ר'", "אליעזר", "אומר", "השבת"]) else
  false

theorem textualCase  :
    (inPassage «nahum-hamedi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 27).take 7 = ["בן", "בתירא", "לא", "מפליג", "בין", "זכרים", "לנקבות"]) ∧
    (rejectedOutright true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «nahum-hamedi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 76).take 2 = ["התם", "בדגנוניתא"]) ∧
    (rejectedOutright s false = true ∧ rejectedOutright true true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NahumTheMedesRejectedRulings

import VerifiedTalmud.Catalog
/-! 48a:15. Record the referral as Rabbi Yirmeya reports it to Rabbi Yitzḥak bar Yosef. The chain recorded in this paragraph ends with Rabbi Elazar son of Rabbi Shimon. -/
namespace Talmud.LungCaseReferral
open Catalog

def words : List String := ["רבי", "יצחק", "בר", "יוסף", "הוה", "קאזיל", "בתריה", "דרבי", "ירמיה", "בשוקא", "דטבחי", "חזנהו", "להנך", "דקיימין", "צמחי", "צמחי", "אמר", "ליה", "לא", "בעי", "מר", "אומצא", "אמר", "ליה", "לית", "לי", "פריטי", "אמר", "ליה", "אקפן", "אנא", "אמר", "ליה", "מה", "אעביד", "לך", "דכי", "אתו", "לקמיה", "דרבי", "יוחנן", "משדר", "להו", "לקמיה", "דרבי", "יהודה", "ברבי", "שמעון", "דמורי", "בה", "משמיה", "דרבי", "אלעזר", "ברבי", "שמעון", "להיתירא", "וליה", "לא", "סבירא", "ליה"]

abbrev refers (p : Person) : Option Person := if p = «rabbi-yochanan-b-napacha» then some «rabbi-yehuda-b-rabbi-shimon» else if p = «rabbi-yehuda-b-rabbi-shimon» then some «rabbi-elazar-b-shimon» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 1).take 3 = ["יצחק", "בר", "יוסף"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 8).take 1 = ["ירמיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 40).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehuda-b-rabbi-shimon» then decide ((words.drop 45).take 3 = ["יהודה", "ברבי", "שמעון"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 52).take 3 = ["אלעזר", "ברבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehuda-b-rabbi-shimon» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 41).take 7 = ["משדר", "להו", "לקמיה", "דרבי", "יהודה", "ברבי", "שמעון"]) ∧
    (refers «rabbi-yochanan-b-napacha» = some «rabbi-yehuda-b-rabbi-shimon») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehuda-b-rabbi-shimon» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 48).take 7 = ["דמורי", "בה", "משמיה", "דרבי", "אלעזר", "ברבי", "שמעון"]) ∧
    (refers «rabbi-yehuda-b-rabbi-shimon» = some «rabbi-elazar-b-shimon» ∧ refers «rabbi-elazar-b-shimon» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LungCaseReferral

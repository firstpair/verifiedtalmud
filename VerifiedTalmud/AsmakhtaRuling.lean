import VerifiedTalmud.Catalog
/-! 168a:14–15. Rabbi Yose holds that an undertaking made as a penalty binds; Rabbi Yehuda holds that it does not. Rabbi Ammi adds that Rabbi Yoḥanan taught the same a first and a second time. -/
namespace Talmud.AsmakhtaRuling
open Catalog

def paragraph14 : List String := ["גמ׳", "במאי", "קמיפלגי", "ר'", "יוסי", "סבר", "אסמכתא", "קניא", "ורבי", "יהודה", "סבר", "אסמכתא", "לא", "קניא"]
def paragraph15 : List String := ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "אמר", "רב", "הלכה", "כרבי", "יוסי", "כי", "אתו", "לקמיה", "דרבי", "אמי", "אמר", "להו", "וכי", "מאחר", "שרבי", "יוחנן", "מלמדנו", "פעם", "ראשונה", "ושניה", "הלכה", "כרבי", "יוסי", "אני", "מה", "אעשה"]

def words : List String := paragraph14 ++ paragraph15
abbrev collects (conditionMet asmakhtaBinds : Bool) := conditionMet && asmakhtaBinds
def link (i : Nat) : Person := if i = 0 then «rav-nachman-b-yaakov» else if i = 1 then «rabbah-b-avuha» else «rav»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 4).take 2 = ["יוסי", "סבר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 3 = ["ורבי", "יהודה", "סבר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 15).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 18).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rav» then decide ((words.drop 21).take 3 = ["אמר", "רב", "הלכה"]) else
  if p = «rabbi-ammi» then decide ((words.drop 29).take 2 = ["דרבי", "אמי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 35).take 2 = ["שרבי", "יוחנן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 8 = ["אסמכתא", "קניא", "ורבי", "יהודה", "סבר", "אסמכתא", "לא", "קניא"]) ∧
    (collects true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 3 = ["הלכה", "כרבי", "יוסי"]) ∧
    (link 0 = «rav-nachman-b-yaakov» ∧ link 1 = «rabbah-b-avuha» ∧ link 2 = «rav») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AsmakhtaRuling

import VerifiedTalmud.Catalog
/-! 5a:3–4. The first flag records that the litigants accepted him as judge, the second that he held a license. Without a license he pays unless they accepted him. Rav and Shmuel say he should take a license from the Exilarch. -/
namespace Talmud.JudgeWhoErredWithoutLicense
open Catalog

def paragraph3 : List String := ["ת\"ש", "דמר", "זוטרא", "בריה", "דר\"נ", "דן", "דינא", "וטעה", "אתא", "לקמיה", "דרב", "יוסף", "א\"ל", "אם", "קיבלוך", "עלייהו", "לא", "תשלם", "ואי", "לא", "זיל", "שלים", "ש\"מ", "כי", "לא", "נקיט", "רשותא", "דיניה", "דינא", "ש\"מ"]
def paragraph4 : List String := ["אמר", "רב", "האי", "מאן", "דבעי", "למידן", "דינא", "ואי", "טעה", "מיבעי", "למיפטרא", "לישקול", "רשותא", "מבי", "ריש", "גלותא", "וכן", "אמר", "שמואל", "לשקול", "רשותא", "מבי", "ריש", "גלותא"]

def words : List String := paragraph3 ++ paragraph4
abbrev mustPay (acceptedByLitigants licensed : Bool) := !acceptedByLitigants && !licensed

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra-b-rav-nachman» then decide ((words.drop 1).take 3 = ["דמר", "זוטרא", "בריה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 9).take 3 = ["לקמיה", "דרב", "יוסף"]) else
  if p = «rav» then decide ((words.drop 30).take 3 = ["אמר", "רב", "האי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 46).take 3 = ["וכן", "אמר", "שמואל"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «mar-zutra-b-rav-nachman» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 5 = ["אם", "קיבלוך", "עלייהו", "לא", "תשלם"]) ∧
    (mustPay a false = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «mar-zutra-b-rav-nachman» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 41).take 5 = ["לישקול", "רשותא", "מבי", "ריש", "גלותא"]) ∧
    (mustPay false true = false ∧ mustPay false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudgeWhoErredWithoutLicense

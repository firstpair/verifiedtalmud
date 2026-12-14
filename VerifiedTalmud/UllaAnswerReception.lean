import VerifiedTalmud.Catalog
/-! 11b:4. Record each sage’s response to the explanation that Rabban Gamliel transferred movables along with land. Ulla and Rabban Gamliel are named as the reporter and the subject. Only the two listeners respond. -/
namespace Talmud.UllaAnswerReception
open Catalog

def words : List String := ["כי", "אתא", "לסורא", "אמר", "להו", "הכי", "אמר", "עולא", "והכי", "אותביתיה", "אמר", "ליה", "ההוא", "מרבנן", "רבן", "גמליאל", "מטלטלי", "אגב", "מקרקעי", "הקנה", "להם", "רבי", "זירא", "קבלה", "רבי", "אבא", "לא", "קבלה"]

abbrev accepted (p : Person) : Option Bool := if p = «rav-zera» then some true else if p = «rabbi-abba» then some false else none

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 7).take 1 = ["עולא"]) else
  if p = «rabban-gamliel» then decide ((words.drop 15).take 1 = ["גמליאל"]) else
  if p = «rav-zera» then decide ((words.drop 22).take 1 = ["זירא"]) else
  if p = «rabbi-abba» then decide ((words.drop 24).take 2 = ["רבי", "אבא"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 21).take 7 = ["רבי", "זירא", "קבלה", "רבי", "אבא", "לא", "קבלה"]) ∧
    (accepted «rav-zera» = some true ∧ accepted «rabbi-abba» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 14).take 7 = ["רבן", "גמליאל", "מטלטלי", "אגב", "מקרקעי", "הקנה", "להם"]) ∧
    (accepted «ulla» = none ∧ accepted «rabban-gamliel» = none ∧ accepted «rav-zera» ≠ accepted «rabbi-abba») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UllaAnswerReception

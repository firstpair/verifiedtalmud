import VerifiedTalmud.Catalog
/-! 107a:5. Record who put a question to whom in this paragraph. Rav Ḥisda traces his own unanswered question through Rav and Rabbi Ḥiyya to Rabbi. -/
namespace Talmud.BeerKiddushInquiryChain
open Catalog

def words : List String := ["בעא", "מיניה", "רב", "הונא", "מרב", "חסדא", "מהו", "לקדושי", "אשיכרא", "אמר", "השתא", "ומה", "פירזומא", "ותאיני", "ואסני", "דבעאי", "מיניה", "מרב", "ורב", "מר'", "חייא", "ורבי", "חייא", "מרבי", "ולא", "פשט", "ליה", "שיכרא", "מיבעיא"]

abbrev asked (p : Person) : Option Person := if p = «rav-huna» then some «rav-chisda» else if p = «rav-chisda» then some «rav» else if p = «rav» then some «rabbi-chiyya» else if p = «rabbi-chiyya» then some «rabi» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 3).take 1 = ["הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 4).take 2 = ["מרב", "חסדא"]) else
  if p = «rav» then decide ((words.drop 17).take 2 = ["מרב", "ורב"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 20).take 1 = ["חייא"]) else
  if p = «rabi» then decide ((words.drop 23).take 1 = ["מרבי"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 9 = ["בעא", "מיניה", "רב", "הונא", "מרב", "חסדא", "מהו", "לקדושי", "אשיכרא"]) ∧
    (asked «rav-huna» = some «rav-chisda») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 15).take 12 = ["דבעאי", "מיניה", "מרב", "ורב", "מר'", "חייא", "ורבי", "חייא", "מרבי", "ולא", "פשט", "ליה"]) ∧
    (asked «rav-chisda» = some «rav» ∧ asked «rav» = some «rabbi-chiyya» ∧ asked «rabbi-chiyya» = some «rabi» ∧ asked «rabi» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeerKiddushInquiryChain

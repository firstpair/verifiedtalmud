import VerifiedTalmud.Catalog
/-! 7b:4–6. Record the alignment stated in the paragraph. The first flag marks Rabbi Akiva’s view. The second marks that he said “except these”. -/
namespace Talmud.ExtraWordsExpounded
open Catalog

def paragraph4 : List String := ["רב", "סבר", "לה", "כרבי", "עקיבא", "דדריש", "לישנא", "יתירא"]
def paragraph5 : List String := ["דתנן", "לא", "את", "הבור", "ולא", "את", "הדות", "אע\"פ", "שכתב", "לו", "עומקא", "ורומא", "וצריך", "ליקח", "לו", "דרך", "דברי", "ר\"ע"]
def paragraph6 : List String := ["וחכ\"א", "א\"צ", "ליקח", "לו", "דרך", "ומודה", "רבי", "עקיבא", "בזמן", "שאמר", "לו", "חוץ", "מאלו", "שאינו", "צריך", "ליקח", "לו", "דרך:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev accordsWith (p : Person) : Option Person := if p = «rav» then some «rabbi-akiva» else none
abbrev mustBuyPath (akivaView saidExcept : Bool) := akivaView && !saidExcept

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["רב", "סבר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 3).take 2 = ["כרבי", "עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 5 = ["רב", "סבר", "לה", "כרבי", "עקיבא"]) ∧
    (accordsWith «rav» = some «rabbi-akiva») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 31).take 13 = ["ומודה", "רבי", "עקיבא", "בזמן", "שאמר", "לו", "חוץ", "מאלו", "שאינו", "צריך", "ליקח", "לו", "דרך:"]) ∧
    (mustBuyPath true e = false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ExtraWordsExpounded

import VerifiedTalmud.Catalog
/-! 32b:8. Rabbi Yoḥanan does not say as Ulla does that one pays and is not flogged. The first flag marks following Ulla, the second that a verse would then be left without use. Ulla’s rule would make “the nakedness of your sister you shall not uncover” useless, so Rabbi Yoḥanan rejects it. -/
namespace Talmud.RabbiYochananAgainstUllaOnFines
open Catalog

def words : List String := ["ורבי", "יוחנן", "מ\"ט", "לא", "אמר", "כעולא", "אם", "כן", "בטלת", "(ויקרא", "יח,", "ט)", "ערות", "אחותך", "לא", "תגלה"]

abbrev paysInsteadOfLashes (followsUlla verseLeftUseless : Bool) : Bool := followsUlla && !verseLeftUseless
abbrev rejecter : Person := «rabbi-yochanan-b-napacha»
abbrev rejected : Person := «ulla»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["ורבי", "יוחנן"]) else
  if p = «ulla» then decide ((words.drop 5).take 1 = ["כעולא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 0).take 2 = ["ורבי", "יוחנן"]) ∧
    (rejecter = «rabbi-yochanan-b-napacha» ∧ rejected = «ulla» ∧ paysInsteadOfLashes true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 12).take 4 = ["ערות", "אחותך", "לא", "תגלה"]) ∧
    (paysInsteadOfLashes true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiYochananAgainstUllaOnFines

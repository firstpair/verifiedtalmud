import VerifiedTalmud.Catalog
/-! 31a:3–4. Represent extension due to possible entry as an open choice. Both readings agree for entry. Allow both answers to the unresolved question. The new case involves service while outside. -/
namespace Talmud.ImmersionOutsideTheCourtyard
open Catalog

def paragraph3 : List String := ["תיבעי", "לבן", "זומא", "תיבעי", "לרבנן", "דפליגי", "עליה", "דר'", "יהודה", "תבעי", "לבן", "זומא", "עד", "כאן", "לא", "מחייב", "בן", "זומא", "אלא", "לגואי", "אבל", "לבראי", "לא", "או", "דילמא", "אתי", "לאימשוכי"]
def paragraph4 : List String := ["תיבעי", "לרבנן", "דפליגי", "עליה", "דרבי", "יהודה", "ע\"כ", "לא", "קאמרי", "רבנן", "התם", "דלא", "קא", "עביד", "עבודה", "אבל", "הכא", "דקא", "עביד", "עבודה", "לא", "או", "דילמא", "לא", "שנא", "תיקו"]

def words : List String := paragraph3 ++ paragraph4
abbrev zoma (inside extendsOutside : Bool) := inside || extendsOutside
abbrev sages (service distinguishes : Bool) := service && distinguishes

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-zoma» then decide ((words.drop 16).take 2 = ["בן", "זומא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 31).take 2 = ["דרבי", "יהודה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «shimon-b-zoma» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 9 = ["תיבעי", "לבן", "זומא", "תיבעי", "לרבנן", "דפליגי", "עליה", "דר'", "יהודה"] ∧
     (words.drop 18).take 9 = ["אלא", "לגואי", "אבל", "לבראי", "לא", "או", "דילמא", "אתי", "לאימשוכי"]) ∧
    (zoma true e = true ∧ zoma false e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (d : Bool) :
    (inPassage «shimon-b-zoma» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 37).take 16 = ["התם", "דלא", "קא", "עביד", "עבודה", "אבל", "הכא", "דקא", "עביד", "עבודה", "לא", "או", "דילמא", "לא", "שנא", "תיקו"]) ∧
    (sages false d = false ∧ sages true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ImmersionOutsideTheCourtyard

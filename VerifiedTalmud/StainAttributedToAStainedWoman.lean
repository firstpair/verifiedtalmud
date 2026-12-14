import VerifiedTalmud.Catalog
/-! 60a:16–19. Rabbi does not let her attribute a stain even to a woman whose blood comes from her own body, so all the more not to one whose stain came from elsewhere. The first flag takes the view of Rabban Shimon ben Gamliel, Rabbi’s father, identified from the abbreviation. She may not attribute a stain to a woman already impure through a stain. Rabbi Yehuda bar Livai has no catalog entry and is not linked. -/
namespace Talmud.StainAttributedToAStainedWoman
open Catalog

def paragraph16 : List String := ["בעא", "מיניה", "ר'", "יוחנן", "מרבי", "יהודה", "בר", "ליואי", "מהו", "לתלות", "כתם", "בכתם", "אליבא", "דרבי", "לא", "תבעי", "לך"]
def paragraph17 : List String := ["השתא", "ומה", "התם", "דקא", "חזיא", "מגופה", "אמרת", "אינה", "תולה", "הכא", "דמעלמא", "קא", "אתי", "לא", "כל", "שכן"]
def paragraph18 : List String := ["כי", "תבעי", "לך", "אליבא", "דרשב\"ג", "התם", "הוא", "דקא", "חזיא", "מגופה", "תליא", "הכא", "דמעלמא", "קאתי", "לא", "תליא", "או", "דלמא", "לא", "שנא"]
def paragraph19 : List String := ["א\"ל", "אין", "תולין", "מה", "טעם", "לפי", "שאין", "תולין"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev mayAttribute (rsbgView toStainedWoman : Bool) := rsbgView && !toStainedWoman

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabi» then decide ((words.drop 13).take 1 = ["דרבי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 37).take 1 = ["דרשב\"ג"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 12).take 5 = ["אליבא", "דרבי", "לא", "תבעי", "לך"]) ∧
    (mayAttribute false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 54).take 7 = ["אין", "תולין", "מה", "טעם", "לפי", "שאין", "תולין"]) ∧
    (mayAttribute true true = false ∧ mayAttribute true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StainAttributedToAStainedWoman

import VerifiedTalmud.Catalog
/-! 54a:5–6. The first flag says the place treats the Sabbatical Year as grave, the second that the person is suspected of violating it. In Rabbi Yehuda’s locale it was grave, which resolves the contradiction between his statements. Called a convert son of a convert, a man retorted that at least he did not eat Sabbatical produce like his accuser; the retort counts only where the Sabbatical Year is grave. -/
namespace Talmud.SabbaticalStringencyInRabbiYehudasPlace
open Catalog

def paragraph5 : List String := ["דרבי", "יהודה", "אדרבי", "יהודה", "לא", "קשיא", "באתריה", "דרבי", "יהודה", "חמירא", "להו", "שביעית"]
def paragraph6 : List String := ["דההוא", "דאמר", "ליה", "לחבירו", "דייר", "בר", "דיירתא", "אמר", "ליה", "אנא", "לא", "אכלי", "פירי", "דשביעית", "כוותך"]

def words : List String := paragraph5 ++ paragraph6
abbrev trusted (sabbaticalStrict suspected : Bool) : Bool := !(sabbaticalStrict && suspected)
abbrev retortStings (sabbaticalStrict accuserEatsIt : Bool) : Bool := sabbaticalStrict && accuserEatsIt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 4 = ["דרבי", "יהודה", "אדרבי", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 6 = ["באתריה", "דרבי", "יהודה", "חמירא", "להו", "שביעית"]) ∧
    (trusted true true = false ∧ trusted false true = true ∧ trusted s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 6 = ["אנא", "לא", "אכלי", "פירי", "דשביעית", "כוותך"]) ∧
    (retortStings true true = true ∧ retortStings false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SabbaticalStringencyInRabbiYehudasPlace

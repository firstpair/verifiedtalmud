import VerifiedTalmud.Catalog
/-! 93a:9–10. He reads the doubled verb hamer yamir to include a woman, since the passage speaks in the masculine; the second flag marks the Rabbis’ “and if”. The Rabbis expound “and if”; either source suffices to include her. -/
namespace Talmud.WomanSubstitutesByHamerYamir
open Catalog

def paragraph9 : List String := ["ורבי", "יהודה", "האי", "המר", "ימיר", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לרבות", "את", "האשה", "דתניא", "לפי", "שכל", "הענין", "כולו", "אינו", "מדבר", "אלא", "בלשון", "זכר", "מה", "סופינו", "לרבות", "את", "האשה", "תלמוד", "לומר", "המר", "ימיר"]
def paragraph10 : List String := ["ורבנן", "דרשי", "מואם", "ור'", "יהודה", "ואם", "לא", "דריש:"]

def words : List String := paragraph9 ++ paragraph10
abbrev womanSubstitutes (doubledVerb andIf : Bool) := doubledVerb || andIf

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 3 = ["ורבי", "יהודה", "האי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 3 = ["לרבות", "את", "האשה"]) ∧
    (womanSubstitutes true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 32).take 3 = ["ורבנן", "דרשי", "מואם"]) ∧
    (womanSubstitutes d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WomanSubstitutesByHamerYamir

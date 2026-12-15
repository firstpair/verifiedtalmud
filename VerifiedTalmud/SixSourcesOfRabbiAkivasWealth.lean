import VerifiedTalmud.Catalog
/-! 50a:6–7. Six: Kalba Savua, the ship’s ram, the log, the sea, the Ishmaelite convoy and the matron. Ben Kalba Savua is the catalog’s Kalva Savua. He gave four zuz; the sailors found only a log on the shore, and it turned out to be full of dinars. The number is the zuz paid, the flag that the log was brought. -/
namespace Talmud.SixSourcesOfRabbiAkivasWealth
open Catalog

def paragraph6 : List String := ["מן", "שית", "מילי", "איעתר", "רבי", "עקיבא", "מן", "כלבא", "שבוע", "מן", "אילא", "דספינתא", "דכל", "ספינתא", "עבדין", "ליה", "מין", "עינא", "זימנא", "חדא", "אנשיוה", "על", "כיף", "ימא", "אתא", "הוא", "אשכחיה"]
def paragraph7 : List String := ["ומן", "גווזא", "דזימנא", "חדא", "יהיב", "ארבעה", "זוזי", "לספונאי", "אמר", "להו", "אייתי", "לי", "מדעם", "ולא", "אשכחו", "אלא", "גווזא", "על", "כיף", "ימא", "אתיוה", "ליה", "אמרו", "ליה", "עביד", "מרנא", "עליה", "אישתכח", "דהוה", "מלי", "דינרי", "דזימנא", "חדא", "טבעת", "ספינתא", "וכולי", "עיסקא", "הוה", "מחית", "בההוא", "גווזא", "ואישתכח", "בההוא", "זימנא"]

def words : List String := paragraph6 ++ paragraph7
abbrev sources : List String := ["Kalba Savua", "ship’s ram", "log", "sea", "Ishmaelite convoy", "matron"]
abbrev paid (zuz : Nat) (foundLog : Bool) : Nat := if foundLog then zuz else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 3).take 3 = ["איעתר", "רבי", "עקיבא"]) else
  if p = «kalva-savua» then decide ((words.drop 6).take 3 = ["מן", "כלבא", "שבוע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «kalva-savua» = true ∧
     (words.drop 0).take 6 = ["מן", "שית", "מילי", "איעתר", "רבי", "עקיבא"]) ∧
    (sources.length = 6 ∧ sources.head? = some "Kalba Savua") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «kalva-savua» = true ∧
     (words.drop 31).take 4 = ["יהיב", "ארבעה", "זוזי", "לספונאי"]) ∧
    (paid 4 true = 4 ∧ paid 4 false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SixSourcesOfRabbiAkivasWealth

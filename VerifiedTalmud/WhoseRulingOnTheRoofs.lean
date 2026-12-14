import VerifiedTalmud.Catalog
/-! 95a:8. A true flag stands for Rav Ḥiyya bar Yosef, a false one for Shmuel. The two tannaim disagree, so exactly one of them can be followed. -/
namespace Talmud.WhoseRulingOnTheRoofs
open Catalog

def words : List String := ["איתמר", "רב", "חייא", "בר", "יוסף", "אמר", "הלכה", "כרבי", "יוסי", "ושמואל", "אמר", "הלכה", "כרבי", "יהודה"]

def rulesLike (hiyya : Bool) : Person := if hiyya then «rabbi-yose-b-chalafta» else «rabbi-yehudah-b-ilai»
abbrev followed (likeYose likeYehuda : Bool) := likeYose != likeYehuda

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 1).take 4 = ["רב", "חייא", "בר", "יוסף"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 2 = ["ושמואל", "אמר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 7).take 2 = ["כרבי", "יוסי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 2 = ["כרבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 3 = ["הלכה", "כרבי", "יוסי"]) ∧
    (rulesLike true = «rabbi-yose-b-chalafta» ∧ rulesLike false = «rabbi-yehudah-b-ilai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 5 = ["ושמואל", "אמר", "הלכה", "כרבי", "יהודה"]) ∧
    (followed y true = true ↔ y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.WhoseRulingOnTheRoofs

import VerifiedTalmud.Catalog
/-! 97b:5–6. Born in field. Preferable. -/
namespace Talmud.SonBornInField
open Catalog

def paragraph5 : List String := ["וכן", "בנו:", "בנו", "מאי", "בעי", "התם", "דבי", "מנשה", "תנא", "בשילדתו", "אמו", "בשדה"]
def paragraph6 : List String := ["ומאי", "אפילו", "הן", "מאה", "דאע\"ג", "דקשיא", "ליה", "ידא", "אפילו", "הכי", "הא", "עדיפא:"]

def words : List String := paragraph5 ++ paragraph6
abbrev born4831 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «menasheh-(amora)» then decide ((words.drop 6).take 2 = ["דבי", "מנשה"]) else
  false

theorem textualCase  :
    (inPassage «menasheh-(amora)» = true ∧
     (words.drop 6).take 6 = ["דבי", "מנשה", "תנא", "בשילדתו", "אמו", "בשדה"]) ∧
    (born4831 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «menasheh-(amora)» = true ∧
     (words.drop 20).take 4 = ["אפילו", "הכי", "הא", "עדיפא:"]) ∧
    (born4831 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SonBornInField

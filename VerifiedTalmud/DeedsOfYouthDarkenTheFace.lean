import VerifiedTalmud.Catalog
/-! 152a:14. The first flag marks sins done in youth, the second old age. He reads shaḥarut as blackening: what one does in youth darkens the face in old age. The flags are as before. The darkening comes in old age, not in youth itself. -/
namespace Talmud.DeedsOfYouthDarkenTheFace
open Catalog

def words : List String := ["ואמר", "רבי", "יצחק", "מאי", "דכתיב", "(קהלת", "יא,", "י)", "כי", "הילדות", "והשחרות", "הבל", "דברים", "שאדם", "עושה", "בילדותו", "משחירים", "פניו", "לעת", "זקנתו"]

abbrev darkens (sinInYouth old : Bool) : Bool := sinInYouth && old

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 0).take 3 = ["ואמר", "רבי", "יצחק"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 8).take 4 = ["כי", "הילדות", "והשחרות", "הבל"]) ∧
    (darkens s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 16).take 4 = ["משחירים", "פניו", "לעת", "זקנתו"]) ∧
    (darkens s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DeedsOfYouthDarkenTheFace

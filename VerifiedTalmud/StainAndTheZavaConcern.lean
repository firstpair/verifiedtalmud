import VerifiedTalmud.Catalog
/-! 52b:10–11. The first flag marks a stain, the second Rabbi Meir’s view. Her reckoning of days is disrupted; on Rabbi Meir’s view she must also be concerned for zava status. The flags are as before. The Rabbis hold that stains never raise the concern of zava status. -/
namespace Talmud.StainAndTheZavaConcern
open Catalog

def paragraph10 : List String := ["מתני׳", "הרואה", "כתם", "הרי", "זו", "מקולקלת"]
def paragraph11 : List String := ["וחוששת", "משום", "זוב", "דברי", "רבי", "מאיר", "וחכ\"א", "אין", "בכתמים", "משום", "זוב"]

def words : List String := paragraph10 ++ paragraph11
abbrev zavaConcern (stain meirView : Bool) : Bool := stain && meirView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 9).take 3 = ["דברי", "רבי", "מאיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 5 = ["הרואה", "כתם", "הרי", "זו", "מקולקלת"]) ∧
    (zavaConcern true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 13).take 4 = ["אין", "בכתמים", "משום", "זוב"]) ∧
    (zavaConcern s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StainAndTheZavaConcern

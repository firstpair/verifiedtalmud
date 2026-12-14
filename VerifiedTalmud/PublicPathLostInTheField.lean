import VerifiedTalmud.Catalog
/-! 100a:3–4. The first flag selects Rabbi Eliezer’s view, the second records that the public lost a path in that very field. Otherwise they would be robbers. One who teaches the limitation to a lost path does not teach Rabba bar Rav Huna’s report that the halakha is against Rabbi Eliezer. -/
namespace Talmud.PublicPathLostInTheField
open Catalog

def paragraph3 : List String := ["לרבי", "אליעזר", "רבים", "גזלנים", "נינהו", "אמר", "רב", "גידל", "אמר", "רב", "כגון", "שאבדה", "להן", "דרך", "באותה", "שדה"]
def paragraph4 : List String := ["אי", "הכי", "אמאי", "אמר", "רבה", "בר", "רב", "הונא", "אמר", "רב", "אין", "הלכה", "כר\"א", "מאן", "דמתני", "הא", "לא", "מתני", "הא"]

def words : List String := paragraph3 ++ paragraph4
abbrev publicChooses (eliezerView pathLostThere : Bool) := eliezerView && pathLostThere
abbrev consistent (teachesLostPath teachesRulingAgainst : Bool) := !(teachesLostPath && teachesRulingAgainst)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 2 = ["לרבי", "אליעזר"]) else
  if p = «rav-giddel» then decide ((words.drop 6).take 2 = ["רב", "גידל"]) else
  if p = «rav» then decide ((words.drop 7).take 4 = ["גידל", "אמר", "רב", "כגון"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 20).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 10).take 6 = ["כגון", "שאבדה", "להן", "דרך", "באותה", "שדה"]) ∧
    (publicChooses true l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 29).take 6 = ["מאן", "דמתני", "הא", "לא", "מתני", "הא"]) ∧
    (consistent true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PublicPathLostInTheField

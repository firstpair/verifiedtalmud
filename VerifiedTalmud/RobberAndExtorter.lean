import VerifiedTalmud.Catalog
/-! 62a:12–13. A true flag denotes a robber and a false flag an extorter. The questioner, Rav Adda son of Rav Avya, has no catalog entry. Rav Huna rules that a forced sale is valid. The resolution limits the name to a seller who did not say that he consents. -/
namespace Talmud.RobberAndExtorter
open Catalog

def paragraph12 : List String := ["א\"ל", "רב", "אדא", "בריה", "דרב", "אויא", "לרב", "אשי", "מה", "בין", "גזלן", "לחמסן", "א\"ל", "חמסן", "יהיב", "דמי", "גזלן", "לא", "יהיב", "דמי"]
def paragraph13 : List String := ["א\"ל", "אי", "יהיב", "דמי", "חמסן", "קרית", "ליה", "והאמר", "רב", "הונא", "תלוה", "וזבין", "זביניה", "זביני", "לא", "קשיא", "הא", "דאמר", "רוצה", "אני", "הא", "דלא", "אמר", "רוצה", "אני"]

def words : List String := paragraph12 ++ paragraph13
abbrev pays (robber : Bool) := !robber
abbrev extorter (paid consented : Bool) := paid && !consented

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 7).take 1 = ["אשי"]) else
  if p = «rav-huna» then decide ((words.drop 29).take 1 = ["הונא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 13).take 7 = ["חמסן", "יהיב", "דמי", "גזלן", "לא", "יהיב", "דמי"]) ∧
    (pays r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 30).take 4 = ["תלוה", "וזבין", "זביניה", "זביני"] ∧
     (words.drop 40).take 5 = ["הא", "דלא", "אמר", "רוצה", "אני"]) ∧
    (extorter true c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RobberAndExtorter

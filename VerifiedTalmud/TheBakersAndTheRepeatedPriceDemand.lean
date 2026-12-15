import VerifiedTalmud.Catalog
/-! 9a:2–3. The proposal concerning the second tithe follows the burden of proof argument for the other tithes. Ulla answers with the treatment of the bakers. Compare consecutive two-word commands and check their position relative to the decision. -/
namespace Talmud.TheBakersAndTheRepeatedPriceDemand
open Catalog

def paragraph2 : List String := ["מעשר", "ראשון", "ומעשר", "עני", "נמי", "לא", "המוציא", "מחבירו", "עליו", "הראיה", "אלא", "מעשר", "שני", "נפרשו", "ונסקו", "וניכלוהו", "בירושלם"]
def paragraph3 : List String := ["אמר", "עולא", "מתוך", "שפרהדרין", "הללו", "חובטין", "אותן", "כל", "י\"ב", "חדש", "ואומרים", "להן", "מכרו", "בזול", "מכרו", "בזול", "לא", "אטרחונהו", "רבנן", "מאי", "פרהדרין", "פורסי"]

def words : List String := paragraph2 ++ paragraph3
abbrev demand68 := paragraph3.drop (paragraph3.idxOf "מכרו")

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 18).take 1 = ["עולא"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     (words.drop 10).take 7 = ["אלא", "מעשר", "שני", "נפרשו", "ונסקו", "וניכלוהו", "בירושלם"] ∧
     (words.drop 17).take 7 = ["אמר", "עולא", "מתוך", "שפרהדרין", "הללו", "חובטין", "אותן"]) ∧
    (paragraph2.idxOf "הראיה" < paragraph2.idxOf "שני" ∧ paragraph2.getLast? = some "בירושלם" ∧ paragraph3.take 2 = ["אמר","עולא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     (words.drop 29).take 7 = ["מכרו", "בזול", "מכרו", "בזול", "לא", "אטרחונהו", "רבנן"]) ∧
    (demand68.take 2 = ["מכרו","בזול"] ∧ (demand68.drop 2).take 2 = demand68.take 2 ∧ (demand68.drop 4).take 3 = ["לא","אטרחונהו","רבנן"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheBakersAndTheRepeatedPriceDemand

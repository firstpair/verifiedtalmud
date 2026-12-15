import VerifiedTalmud.Catalog
/-! 88a:20. Identify the possessive ending in the proposed alternative and the shorter form following the same verbal sequence. Compare the two roles in the final paired clauses. Their reversal supplies the stylistic explanation offered here. -/
namespace Talmud.SymmetricWordingOfFathersAndChildren
open Catalog

def words : List String := ["וכ\"ת", "לכתוב", "רחמנא", "ובנים", "לא", "יומתו", "על", "אבותיהם", "למה", "לי", "דכתב", "רחמנא", "ובנים", "לא", "יומתו", "על", "אבות", "דמשמע", "לא", "יומתו", "על", "פי", "בנים", "שאין", "להם", "חייס", "אבות", "איידי", "דכתב", "לא", "יומתו", "אבות", "על", "בנים", "כתב", "נמי", "ובנים", "לא", "יומתו", "על", "אבות:"]

abbrev mirrored75 := words.drop (words.idxOf "איידי" + 2)

theorem textualCase  :
    ((words.drop 1).take 7 = ["לכתוב", "רחמנא", "ובנים", "לא", "יומתו", "על", "אבותיהם"] ∧
     (words.drop 10).take 7 = ["דכתב", "רחמנא", "ובנים", "לא", "יומתו", "על", "אבות"]) ∧
    ((words.drop (words.idxOf "ובנים")).take 5 = ["ובנים","לא","יומתו","על","אבותיהם"] ∧ words.count "אבותיהם" = 1 ∧ words.count "אבות" = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 14 = ["איידי", "דכתב", "לא", "יומתו", "אבות", "על", "בנים", "כתב", "נמי", "ובנים", "לא", "יומתו", "על", "אבות:"]) ∧
    (mirrored75.take 5 = ["לא","יומתו","אבות","על","בנים"] ∧ mirrored75.drop 7 = ["ובנים","לא","יומתו","על","אבות:"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SymmetricWordingOfFathersAndChildren

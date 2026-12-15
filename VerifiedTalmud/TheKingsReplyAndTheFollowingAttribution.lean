import VerifiedTalmud.Catalog
/-! 13b:22. Segment the quotation into its three-word opening about silver and the longer clause about the people. Rabbi Abba’s reporting formula closes the paragraph. His interpretation follows elsewhere. -/
namespace Talmud.TheKingsReplyAndTheFollowingAttribution
open Catalog

def words : List String := ["ויאמר", "המלך", "להמן", "הכסף", "נתון", "לך", "והעם", "לעשות", "בו", "כטוב", "בעיניך", "אמר", "רבי", "אבא"]

abbrev recipient := «haman»
abbrev interpreter := «rabbi-abba»
abbrev reply := (words.drop 3).take 8
abbrev attribution := words.drop 11

def inPassage (p : Person) : Bool :=
  if p = «haman» then decide ((words.drop 2).take 1 = ["להמן"]) else
  if p = «rabbi-abba» then decide ((words.drop 12).take 2 = ["רבי", "אבא"]) else
  false

theorem textualCase  :
    (inPassage «haman» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 0).take 6 = ["ויאמר", "המלך", "להמן", "הכסף", "נתון", "לך"] ∧
     (words.drop 6).take 5 = ["והעם", "לעשות", "בו", "כטוב", "בעיניך"]) ∧
    (recipient = «haman» ∧ reply.take 3 = ["הכסף","נתון","לך"] ∧ reply.drop 3 = ["והעם","לעשות","בו","כטוב","בעיניך"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «haman» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 9).take 5 = ["כטוב", "בעיניך", "אמר", "רבי", "אבא"]) ∧
    (recipient ≠ interpreter ∧ attribution = ["אמר","רבי","אבא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheKingsReplyAndTheFollowingAttribution

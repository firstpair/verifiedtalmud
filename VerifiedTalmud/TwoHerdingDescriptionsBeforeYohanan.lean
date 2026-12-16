import VerifiedTalmud.Catalog
/-! 26a:20. The report uses the first person plural and describes herders of cattle. Yohanan addresses them in the second person and substitutes sheep for cattle while retaining the term for herders. -/
namespace Talmud.TwoHerdingDescriptionsBeforeYohanan
open Catalog

def words : List String := ["כי", "אתו", "לקמיה", "דרבי", "יוחנן", "אמרו", "ליה", "קרי", "לן", "רועי", "בקר", "ולא", "אמר", "ליה", "מר", "ולא", "מידי", "אמר", "להו", "ואי", "קרי", "לכו", "רועי", "צאן", "מאי", "אמינא", "ליה"]

abbrev labels115 := [words[9]!,words[22]!]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["דרבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["כי", "אתו", "לקמיה", "דרבי", "יוחנן"] ∧
     (words.drop 7).take 4 = ["קרי", "לן", "רועי", "בקר"]) ∧
    ((words.drop 8).take 3 = ["לן","רועי","בקר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 8 = ["ואי", "קרי", "לכו", "רועי", "צאן", "מאי", "אמינא", "ליה"]) ∧
    (labels115 = ["רועי","רועי"] ∧ (words.drop 21).take 3 = ["לכו","רועי","צאן"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoHerdingDescriptionsBeforeYohanan

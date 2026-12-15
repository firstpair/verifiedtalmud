import VerifiedTalmud.Catalog
/-! 149b:12. Read the two reporting formulas in sequence, from Rabbi Yitzḥak to the authority he cites. The book cited as scriptural support is distinct from both rabbinic speakers. -/
namespace Talmud.TheAttributionOfTheRuinsWarning
open Catalog

def words : List String := ["ואמר", "ר'", "יצחק", "אמר", "ר'", "יוחנן", "אסור", "לעמוד", "בביתו", "של", "אותו", "רשע", "שנא'", "(ישעיהו", "יג,", "כא)", "ושעירים", "ירקדו", "שם"]

abbrev chain := [«rabbi-yitzhak»,«rabbi-yochanan-b-napacha»]
abbrev sourceBook := «isaiah»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 1).take 2 = ["ר'", "יצחק"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["ר'", "יוחנן"]) else
  if p = «isaiah» then decide ((words.drop 13).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 0).take 6 = ["ואמר", "ר'", "יצחק", "אמר", "ר'", "יוחנן"] ∧
     (words.drop 6).take 6 = ["אסור", "לעמוד", "בביתו", "של", "אותו", "רשע"]) ∧
    (chain.head? = some «rabbi-yitzhak» ∧ chain.getLast? = some «rabbi-yochanan-b-napacha» ∧ chain.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 12).take 7 = ["שנא'", "(ישעיהו", "יג,", "כא)", "ושעירים", "ירקדו", "שם"]) ∧
    (sourceBook ∉ chain ∧ chain.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheAttributionOfTheRuinsWarning

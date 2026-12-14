import VerifiedTalmud.Catalog
/-! 5b:5–6. The first flag selects the strict view attributed to Rabbi Yehuda, the second records that the party went about seeking witnesses. Here the woman sought witnesses, so the suspicion holds even for the Rabbis. -/
namespace Talmud.WomanSeekingWitnesses
open Catalog

def paragraph5 : List String := ["לימא", "ריש", "לקיש", "דאמר", "כרבי", "יהודה", "ורבי", "יוחנן", "דאמר", "כרבנן"]
def paragraph6 : List String := ["אמר", "לך", "ריש", "לקיש", "אנא", "דאמרי", "לך", "אפי'", "לרבנן", "עד", "כאן", "לא", "קא", "אמרי", "רבנן", "התם", "דליכא", "דקא", "מהדר", "אבל", "הכא", "איכא", "הא", "דקא", "מהדרא"]

def words : List String := paragraph5 ++ paragraph6
abbrev suspect (strictView seeksWitnesses : Bool) := strictView || seeksWitnesses

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 3 = ["לימא", "ריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 3 = ["ורבי", "יוחנן", "דאמר"]) else
  false

theorem textualCase (v s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 10 = ["לימא", "ריש", "לקיש", "דאמר", "כרבי", "יהודה", "ורבי", "יוחנן", "דאמר", "כרבנן"]) ∧
    (suspect v s = false ↔ v = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases s <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 29).take 6 = ["אבל", "הכא", "איכא", "הא", "דקא", "מהדרא"]) ∧
    (suspect v true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.WomanSeekingWitnesses

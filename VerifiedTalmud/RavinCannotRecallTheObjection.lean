import VerifiedTalmud.Catalog
/-! 29a:25. The flag marks the author of the objection. Rabbi Yosei son of Rabbi Ḥanina raised it against Rabbi Yehoshua ben Levi; Ravin reported it when he came from Eretz Yisrael. The flags mark that he heard who objected and that he heard the argument. Ravin knew that the objection concerned the forgetful woman but said he did not know what it was, so the second flag is false. -/
namespace Talmud.RavinCannotRecallTheObjection
open Catalog

def words : List String := ["כי", "אתא", "רבין", "אמר", "מתיב", "רבי", "יוסי", "ברבי", "חנינא", "טועה", "ולא", "ידענא", "מאי", "תיובתא", "מאי", "היא", "דתניא"]

abbrev transmits (objector : Bool) : Person := if objector then «rabbi-yose-b-chanina» else «ravin»
abbrev knowsObjection (heardName heardArgument : Bool) : Bool := heardName && heardArgument

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 2).take 1 = ["רבין"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 5).take 4 = ["רבי", "יוסי", "ברבי", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 0).take 10 = ["כי", "אתא", "רבין", "אמר", "מתיב", "רבי", "יוסי", "ברבי", "חנינא", "טועה"]) ∧
    (transmits true = «rabbi-yose-b-chanina» ∧ transmits false = «ravin») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n a : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 10).take 4 = ["ולא", "ידענא", "מאי", "תיובתא"]) ∧
    (knowsObjection n a = true ↔ n = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases a <;> decide

end Talmud.RavinCannotRecallTheObjection

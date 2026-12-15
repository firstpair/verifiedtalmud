import VerifiedTalmud.Catalog
/-! 12a:2–5. The flags mark that the nest was specified and that a bird flew away. For an unspecified nest he takes a mate for the second; a specified nest has no remedy. ר"ל is Reish Lakish, who uses this to object to Rabbi Yoḥanan. The flags mark that the unknown item stays fixed in its place and that it is unknown which one it is. He speaks of a woman, who does not move; the birds do move, so there is no prohibition by doubt. -/
namespace Talmud.ReishLakishNestAndTheFixedWoman
open Catalog

def paragraph2 : List String := ["איתיביה", "ר\"ל", "לרבי", "יוחנן", "קן", "סתומה", "שפרחה", "גוזל", "אחד", "מהן", "לאויר", "העולם", "או", "שפרחה", "לבין", "חטאות", "המתות", "או", "שמת", "אחד", "מהן", "יקח", "זוג", "לשני"]
def paragraph3 : List String := ["ואילו", "קן", "מפורשת", "אין", "לו", "תקנה"]
def paragraph4 : List String := ["ואילו", "שאר", "קינין", "בעלמא", "מיתקנן", "ואמאי", "לימא", "כל", "חדא", "וחדא", "דלמא", "האי", "ניהו"]
def paragraph5 : List String := ["אמר", "ליה", "קאמינא", "אנא", "אשה", "דלא", "ניידא", "ואמרת", "לי", "את", "איסורא", "דנייד"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev nestRemedy (specified flewAway : Bool) : Bool := !specified || !flewAway
abbrev forbiddenByDoubt (fixedPlace unknownWhich : Bool) : Bool := fixedPlace && unknownWhich

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 1 = ["ר\"ל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["לרבי", "יוחנן"]) else
  false

theorem textualCase (s f : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 3 = ["יקח", "זוג", "לשני"]) ∧
    (nestRemedy s f = false ↔ s = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (p u : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 45).take 10 = ["קאמינא", "אנא", "אשה", "דלא", "ניידא", "ואמרת", "לי", "את", "איסורא", "דנייד"]) ∧
    (forbiddenByDoubt p u = true ↔ p = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases u <;> decide

end Talmud.ReishLakishNestAndTheFixedWoman

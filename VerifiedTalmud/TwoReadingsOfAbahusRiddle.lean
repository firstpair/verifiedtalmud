import VerifiedTalmud.Catalog
/-! 53b:14–16. The sages ask Abbahu about Elai, here identified as the amora in conversation with Abbahu. The following reports end respectively with woman and tractate. Both use the same middle word in the report formula. Only the final word is needed to distinguish these readings. -/
namespace Talmud.TwoReadingsOfAbahusRiddle
open Catalog

def paragraph14 : List String := ["אמרו", "ליה", "רבנן", "לרבי", "אבהו", "הצפיננו", "היכן", "רבי", "אלעאי", "צפון", "אמר", "להן", "עלץ", "בנערה", "אהרונית", "אחרונית", "עירנית", "והנעירתו"]
def paragraph15 : List String := ["אמרי", "לה", "אשה"]
def paragraph16 : List String := ["ואמרי", "לה", "מסכתא"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev reading104 (tractate : Bool) := if tractate then paragraph16.getLast? else paragraph15.getLast?

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 3).take 2 = ["לרבי", "אבהו"]) else
  if p = «rabbi-ilai-(ii)» then decide ((words.drop 7).take 2 = ["רבי", "אלעאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-ilai-(ii)» = true ∧
     (words.drop 3).take 7 = ["לרבי", "אבהו", "הצפיננו", "היכן", "רבי", "אלעאי", "צפון"] ∧
     (words.drop 18).take 3 = ["אמרי", "לה", "אשה"] ∧
     (words.drop 21).take 3 = ["ואמרי", "לה", "מסכתא"]) ∧
    (paragraph15.length = 3 ∧ paragraph16.length = 3 ∧ reading104 false ≠ reading104 true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-ilai-(ii)» = true ∧
     (words.drop 18).take 3 = ["אמרי", "לה", "אשה"] ∧
     (words.drop 21).take 3 = ["ואמרי", "לה", "מסכתא"]) ∧
    (paragraph15[1]? = paragraph16[1]? ∧ (reading104 a = reading104 b ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoReadingsOfAbahusRiddle

import VerifiedTalmud.Catalog
/-! 39b:8–10. The reconstruction adds a connective word after the introduction. It retains the original wording of the instruction to write the writ. The original three-word opening consequently occurs only once. After the added introductory wording, the final contrast in the two versions is unchanged. Compare every word from the opening reference to the healthy man through the end of each report. -/
namespace Talmud.GamlielAndTheRepeatedCaseOfTheWrit
open Catalog

def paragraph8 : List String := ["ומעשה", "בבריא", "שאמר", "כתבו", "גט", "לאשתי", "ועלה", "לגג", "ונפל", "ומת", "אמר", "רשב\"ג", "אם", "מעצמו", "נפל", "ה\"ז", "גט", "ואם", "הרוח", "דחתו", "אינו", "גט"]
def paragraph9 : List String := ["והוינן", "בה", "מעשה", "לסתור"]
def paragraph10 : List String := ["חסורי", "מיחסרא", "והכי", "קתני", "אם", "הוכיח", "סופו", "על", "תחלתו", "ה\"ז", "גט", "ומעשה", "נמי", "בבריא", "שאמר", "כתבו", "גט", "לאשתי", "ועלה", "לגג", "ונפל", "ומת", "אמר", "רשב\"ג", "אם", "מעצמו", "נפל", "ה\"ז", "גט", "ואם", "הרוח", "דחתו", "אינו", "גט"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
def examples := (List.range words.length).filter fun i => (words.drop i).take 3 == words.take 3

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 11).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 6 = ["ומעשה", "בבריא", "שאמר", "כתבו", "גט", "לאשתי"] ∧
     (words.drop 37).take 7 = ["ומעשה", "נמי", "בבריא", "שאמר", "כתבו", "גט", "לאשתי"]) ∧
    (examples = [0] ∧ (words.drop 1).take 5 = (words.drop 37 |>.drop 2).take 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 30).take 7 = ["אם", "הוכיח", "סופו", "על", "תחלתו", "ה\"ז", "גט"] ∧
     (words.drop 10).take 12 = ["אמר", "רשב\"ג", "אם", "מעצמו", "נפל", "ה\"ז", "גט", "ואם", "הרוח", "דחתו", "אינו", "גט"]) ∧
    ((words.drop 1).take 21 = words.drop 39) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GamlielAndTheRepeatedCaseOfTheWrit

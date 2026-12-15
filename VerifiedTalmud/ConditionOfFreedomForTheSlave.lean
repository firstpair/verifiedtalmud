import VerifiedTalmud.Catalog
/-! 23b:9–10. The flags mark that the giver said “acquire” and that he said only “on condition that you go free”. Where he said acquire, the slave acquires and his master acquires through him. Rabbi Elazar here is the Amora Rabbi Elazar ben Pedat, explaining a tannaitic dispute. Rabbi Meir: the condition means nothing, so the master acquires and the slave is not freed. The Rabbis: the money was not given to the master at all, so the slave goes free. -/
namespace Talmud.ConditionOfFreedomForTheSlave
open Catalog

def paragraph9 : List String := ["ור'", "אלעזר", "אמר", "כל", "כי", "האי", "גוונא", "דכולי", "עלמא", "לא", "פליגי", "דקני", "עבד", "וקני", "רביה", "והכא", "במאי", "עסקינן", "כגון", "דאקני", "ליה", "אחר", "מנה", "ואמר", "ליה", "על", "מנת", "שתצא", "בו", "לחירות"]
def paragraph10 : List String := ["ר\"מ", "סבר", "כי", "אמר", "ליה", "קני", "קני", "עבד", "וקני", "רביה", "וכי", "אמר", "ליה", "על", "מנת", "לא", "כלום", "קאמר", "ליה", "ורבנן", "סברי", "לדידיה", "נמי", "הא", "לא", "קא", "מקני", "ליה", "דהא", "לא", "אמר", "ליה", "אלא", "על", "מנת", "שתצא", "בו", "לחירות"]

def words : List String := paragraph9 ++ paragraph10
abbrev masterAcquires (saidAcquire conditionOnly : Bool) : Bool := saidAcquire && !conditionOnly
abbrev freed (meirView conditionOnly : Bool) : Bool := !meirView && conditionOnly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 2 = ["ור'", "אלעזר"]) else
  if p = «rabbi-meir» then decide ((words.drop 30).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 11).take 4 = ["דקני", "עבד", "וקני", "רביה"]) ∧
    (masterAcquires true false = true ∧ masterAcquires false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 49).take 9 = ["ורבנן", "סברי", "לדידיה", "נמי", "הא", "לא", "קא", "מקני", "ליה"]) ∧
    (freed false true = true ∧ freed true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ConditionOfFreedomForTheSlave

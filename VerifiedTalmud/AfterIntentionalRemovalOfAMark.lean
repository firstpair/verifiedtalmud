import VerifiedTalmud.Catalog
/-! 34b:1–2. NewCleared records a new mark subsequently ruled pure. Isolate the penalty associated with the previous mark. Model the two stated grounds for release as full spread or reduction of the original mark below the threshold. -/
namespace Talmud.AfterIntentionalRemovalOfAMark
open Catalog

def paragraph1 : List String := ["ונקצצה", "טהור", "קצצה", "מתכוין", "רבי", "אליעזר", "אומר", "לכשיולד", "לו", "נגע", "אחר", "יטהר", "הימנו"]
def paragraph2 : List String := ["וחכ\"א", "עד", "שתפרח", "בכולו", "או", "עד", "שתמעט", "בהרתו", "מכגריס"]

def words : List String := paragraph1 ++ paragraph2
abbrev released (eliezer intentional newCleared spread shrank : Bool) := !intentional || (if eliezer then newCleared else spread || shrank)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (n s r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 2 = ["ונקצצה", "טהור"] ∧
     (words.drop 2).take 11 = ["קצצה", "מתכוין", "רבי", "אליעזר", "אומר", "לכשיולד", "לו", "נגע", "אחר", "יטהר", "הימנו"]) ∧
    (released true false n s r = true ∧ released true true n s r = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases s <;> cases r <;> decide

theorem consequence (s r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 13).take 9 = ["וחכ\"א", "עד", "שתפרח", "בכולו", "או", "עד", "שתמעט", "בהרתו", "מכגריס"]) ∧
    (released false true true s r = false ↔ s = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.AfterIntentionalRemovalOfAMark

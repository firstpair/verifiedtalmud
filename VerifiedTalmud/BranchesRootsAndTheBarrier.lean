import VerifiedTalmud.Catalog
/-! 22a:11. Contrast the opening suggestion with the reply locating the division in the roots. The baraita cited for Rabbi Yehuda HaNasi and Rabban Shimon ben Gamliel can be read differently whenever only one component crosses. Compare the two explanations of what happens after a rocky partition separates the roots. Recombination can change the result precisely where both the division and the barrier exist. This is the account proposed in the discussion. -/
namespace Talmud.BranchesRootsAndTheBarrier
open Catalog

def words : List String := ["מאי", "לאו", "מקצת", "נופו", "בארץ", "ומקצת", "נופו", "בחוצה", "לארץ"]
def context22ap10 : List String := ["ואכתי", "בדאשרוש", "לא", "פליגי", "והא", "תניא", "אילן", "מקצתו", "בארץ", "ומקצתו", "בחוצה", "לארץ", "טבל", "וחולין", "מעורבין", "זה", "בזה", "דברי", "רבי", "רשב\"ג", "אומר", "הגדל", "בחיוב", "חייב", "והגדל", "בפטור", "פטור"]
def context22ap12 : List String := ["לא", "מקצת", "שרשין", "בארץ", "ומקצת", "שרשין", "בחוצה", "לארץ", "ומאי", "טעמא", "דרשב\"ג", "דמפסיק", "צונמא"]
def context22ap13 : List String := ["מאי", "טעמא", "דרבי", "דהדרי", "ערבי"]


def straddles (rootReading roots branches : Bool) := if rootReading then roots else branches
def mixed (splitRoots stone reunite : Bool) := splitRoots && (!stone || reunite)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((context22ap10.drop 17).take 2 = ["דברי", "רבי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context22ap10.drop 19).take 2 = ["רשב\"ג", "אומר"]) else
  false

theorem ambiguity (r b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (context22ap12.drop 0).take 8 = ["לא", "מקצת", "שרשין", "בארץ", "ומקצת", "שרשין", "בחוצה", "לארץ"] ∧
     (words.drop 2).take 7 = ["מקצת", "נופו", "בארץ", "ומקצת", "נופו", "בחוצה", "לארץ"]) ∧
    (straddles true r b ≠ straddles false r b ↔ r ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases b <;> decide

theorem stone (r stone : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (context22ap12.drop 0).take 8 = ["לא", "מקצת", "שרשין", "בארץ", "ומקצת", "שרשין", "בחוצה", "לארץ"] ∧
     (context22ap12.drop 11).take 2 = ["דמפסיק", "צונמא"] ∧
     (context22ap13.drop 3).take 2 = ["דהדרי", "ערבי"] ∧
     (words.drop 0).take 5 = ["מאי", "לאו", "מקצת", "נופו", "בארץ"]) ∧
    (mixed r stone true ≠ mixed r stone false ↔ r = true ∧ stone = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases stone <;> decide

end Talmud.BranchesRootsAndTheBarrier

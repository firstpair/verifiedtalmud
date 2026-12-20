import VerifiedTalmud.Catalog
/-! 117b:3, 117b:4. Model a proposed concern that depends upon distress already experienced. The prospect of a future dispute alone does not meet this narrower test. Limit the comparison to the listed patterns. Established marriage suffices in the stated one-against-one case. Do not decide the unstated tie before marriage, addressed by Ulla’s objection. -/
namespace Talmud.PastDistressAndCompetingWitnesses
open Catalog

def paragraph3 : List String := ["דלמא", "שאני", "התם", "דרגיש", "לה", "צערא:"]
def paragraph4 : List String := ["מתני׳", "עד", "אומר", "מת", "ונשאת", "ובא", "אחד", "ואמר", "לא", "מת", "הרי", "זו", "לא", "תצא", "עד", "אומר", "מת", "ושנים", "אומרים", "לא", "מת", "אע\"פ", "שנשאת", "תצא", "שנים", "אומרים", "מת", "ועד", "אומר", "לא", "מת", "אע\"פ", "שלא", "נשאת", "תנשא:"]
def context117bp1 : List String := ["ת\"ש", "אמרה", "מת", "בעלי", "ואח\"כ", "מת", "חמי", "תנשא", "ותטול", "כתובה", "וחמותה", "אסורה", "מ\"ט", "חמותה", "אסורה", "לאו", "משום", "דאמרינן", "לא", "בעלה", "מיית", "ולא", "חמיה", "מיית", "והא", "דקאמרה", "הכי", "לקלקולא", "לחמותה", "הוא", "דקמיכוונא"]
def context117bp2 : List String := ["סברה", "לבתר", "שעתא", "לא", "תיתי", "תצטערן"]
def context117bp5 : List String := ["גמ׳", "טעמא", "דנשאת", "הא", "לא", "נשאת", "לא", "תנשא", "והאמר", "עולא", "כ\"מ", "שהאמינה", "תורה", "עד", "אחד", "הרי", "כאן", "שנים", "ואין", "דבריו", "של", "אחד", "במקום", "שנים"]
def words : List String := paragraph3 ++ paragraph4

def proceed (yes no : Nat) (established : Bool) :=
  decide (no < yes) || (decide (yes = no) && established)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context117bp5.drop 8).take 2 = ["והאמר", "עולא"]) else
  false

theorem previousDealings (possible previous : Bool) :
    ((context117bp1.drop 27).take 4 = ["לקלקולא", "לחמותה", "הוא", "דקמיכוונא"] ∧
     (context117bp2.drop 3).take 3 = ["לא", "תיתי", "תצטערן"] ∧
     (words.drop 0).take 6 = ["דלמא", "שאני", "התם", "דרגיש", "לה", "צערא:"]) ∧
    ((possible && previous) ≠ possible ↔ possible = true ∧ previous = false) := by
  refine ⟨by decide, ?_⟩
  cases possible <;> cases previous <;> decide

theorem threeWitnessPatterns :
    (inPassage «ulla» = true ∧
     (words.drop 7).take 13 = ["עד", "אומר", "מת", "ונשאת", "ובא", "אחד", "ואמר", "לא", "מת", "הרי", "זו", "לא", "תצא"] ∧
     (words.drop 20).take 7 = ["עד", "אומר", "מת", "ושנים", "אומרים", "לא", "מת"] ∧
     (words.drop 30).take 7 = ["שנים", "אומרים", "מת", "ועד", "אומר", "לא", "מת"]) ∧
    (proceed 1 1 true = true ∧ proceed 1 2 true = false ∧ proceed 2 1 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PastDistressAndCompetingWitnesses

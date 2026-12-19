import VerifiedTalmud.Catalog
/-! 16b:18–22. In the defense of Reish Lakish, carrying to the vessel precedes placement in it. Carrying to the altar comes afterward. Fix this service order. The broad label of burning can cover both carrying and placing. The explicit verb for placing still describes the later step and does not itself say carrying. -/
namespace Talmud.ConveyingBeforeTheVessel
open Catalog

def paragraph18 : List String := ["תא", "שמע", "בד\"א", "בקמיצה", "ובמתן", "כלי", "ובהילוך"]
def paragraph19 : List String := ["מאי", "לאו", "הילוך", "דהקטרה", "לא", "הילוך", "דמתן", "כלי"]
def paragraph20 : List String := ["אי", "הכי", "במתן", "כלי", "ובהילוך", "בהילוך", "ובמתן", "כלי", "מיבעי", "ליה", "הא", "לא", "קשיא", "תני", "הכי"]
def paragraph21 : List String := ["בא", "לו", "להקטרה", "בא", "לו", "להולכה", "מיבעי", "ליה", "הא", "לא", "קשיא", "כיון", "דהולכה", "צורך", "דהקטרה", "היא", "קרי", "לה", "הקטרה"]
def paragraph22 : List String := ["אלא", "נתן", "את", "הקומץ", "בשתיקה", "הוליך", "מיבעי", "ליה", "קשיא:"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22
def context16bp10 : List String := ["אמר", "ר'", "יוחנן", "הולכה", "כקמיצה", "וריש", "לקיש", "אמר", "הולכה", "כהקטרה"]
inductive Step where
  | take | carryToVessel | vessel | carryToAltar | place
  deriving DecidableEq
def rank : Step → Nat
  | .take => 0
  | .carryToVessel => 1
  | .vessel => 2
  | .carryToAltar => 3
  | .place => 4
def underBurning (s : Step) := decide (3 ≤ rank s)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context16bp10.drop 5).take 3 = ["וריש", "לקיש", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 3).take 4 = ["בקמיצה", "ובמתן", "כלי", "ובהילוך"] ∧
     (words.drop 11).take 4 = ["לא", "הילוך", "דמתן", "כלי"] ∧
     (words.drop 20).take 5 = ["בהילוך", "ובמתן", "כלי", "מיבעי", "ליה"]) ∧
    (rank .carryToVessel < rank .vessel ∧ rank .vessel < rank .carryToAltar) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Step) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 41).take 8 = ["כיון", "דהולכה", "צורך", "דהקטרה", "היא", "קרי", "לה", "הקטרה"] ∧
     (words.drop 54).take 4 = ["הוליך", "מיבעי", "ליה", "קשיא:"]) ∧
    ((underBurning x = true ↔ x = .carryToAltar ∨ x = .place) ∧ rank .carryToAltar ≠ rank .place) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.ConveyingBeforeTheVessel

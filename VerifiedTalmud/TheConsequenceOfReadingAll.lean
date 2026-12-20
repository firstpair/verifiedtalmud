import VerifiedTalmud.Catalog
/-! 43b:15. Read Ze’eiri’s altar ruling through Rabbi Eliezer’s inclusive term and follow the accepted extension to Passover leaven. At a common threshold, identify exactly the shortfall that permitted matter makes up. The answer opposes Abaye’s view of even a smaller offering. With a positive prohibited component and the total still short of an olive bulk, the two tests diverge even after joining. -/
namespace Talmud.TheConsequenceOfReadingAll
open Catalog

def words : List String := ["אי", "הכי"]
def context43bp13 : List String := ["וזעירי", "אמר", "אף", "שאור", "בל", "תקטירו"]
def context43bp14 : List String := ["כמאן", "כר\"א", "דדריש", "כל"]
def context44ap2 : List String := ["אין", "הכי", "נמי", "ולאפוקי", "מדאביי", "דאמר", "יש", "הקטרה", "לפחות", "מכזית", "קמשמע", "לן", "דהקטרה", "לאו", "לפחות", "מכזית"]
def context44ap1 : List String := ["לענין", "חמץ", "בפסח", "נמי"]


def combined (bad allowed target : Nat) := decide (target ≤ bad + allowed)
def alone (bad target : Nat) := decide (target ≤ bad)

def inPassage (p : Person) : Bool :=
  if p = «zeiri» then decide ((context43bp13.drop 0).take 2 = ["וזעירי", "אמר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context43bp14.drop 1).take 3 = ["כר\"א", "דדריש", "כל"]) else
  if p = «abaye» then decide ((context44ap2.drop 4).take 6 = ["מדאביי", "דאמר", "יש", "הקטרה", "לפחות", "מכזית"]) else
  false

theorem extension (b a t : Nat) :
    (inPassage «zeiri» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context44ap1.drop 0).take 4 = ["לענין", "חמץ", "בפסח", "נמי"] ∧
     (context44ap2.drop 0).take 3 = ["אין", "הכי", "נמי"] ∧
     (words.drop 0).take 2 = ["אי", "הכי"]) ∧
    (combined b a t ≠ alone b t ↔ b < t ∧ t ≤ b+a) := by
  refine ⟨by decide, ?_⟩
  simp [combined, alone] <;> omega

theorem specificPoint (b a t : Nat) :
    (inPassage «zeiri» = true ∧
     inPassage «abaye» = true ∧
     (context44ap1.drop 0).take 4 = ["לענין", "חמץ", "בפסח", "נמי"] ∧
     (words.drop 0).take 2 = ["אי", "הכי"]) ∧
    (0 < b → b + a < t → combined b a t ≠ decide (0 < b)) := by
  refine ⟨by decide, ?_⟩
  simp [combined] <;> omega

end Talmud.TheConsequenceOfReadingAll

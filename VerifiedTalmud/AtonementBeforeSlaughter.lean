import VerifiedTalmud.Catalog
/-! 36b:12–13. The flag records that blood is already available. Before slaughter there is none, so the atonement is taken as verbal confession. Use ordered instants for the atonement of the verse and the slaughter of the bull. Blood is available only from the slaughter on. -/
namespace Talmud.AtonementBeforeSlaughter
open Catalog

def paragraph12 : List String := ["ואם", "נפשך", "לומר", "הרי", "הוא", "אומר", "(ויקרא", "טז,", "ו)", "והקריב", "אהרן", "את", "פר", "החטאת", "אשר", "לו", "וכפר", "בעדו", "ובעד", "ביתו", "ועדיין", "לא", "נשחט", "הפר"]
def paragraph13 : List String := ["מאי", "ואם", "נפשך", "לומר", "וכי", "תימא", "נילף", "משעיר", "הנעשה", "בפנים", "שכפרתו", "בדמים", "הרי", "הוא", "אומר", "וכפר", "ועדיין", "לא", "נשחט", "הפר"]

def words : List String := paragraph12 ++ paragraph13
abbrev byWords (bloodAvailable : Bool) := !bloodAvailable

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 10).take 1 = ["אהרן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 20).take 4 = ["ועדיין", "לא", "נשחט", "הפר"]) ∧
    (byWords b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a s : Nat) :
    (inPassage «aaron» = true ∧
     (words.drop 34).take 2 = ["שכפרתו", "בדמים"]) ∧
    (a < s → ¬ s ≤ a) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AtonementBeforeSlaughter

import VerifiedTalmud.Catalog
/-! 10a:3–4. For the impure flesh before sprinkling and lesser offerings’ portions already raised, suppose the remaining service has no compensable loss. Both cases then give the same answer. Count a missed priestly burning or a missed turning of the altar portions as possible losses. In this model requiring both exemptions rules out each candidate separately. -/
namespace Talmud.TheLossInTheTwoRemainingRites
open Catalog

def paragraph3 : List String := ["פשיטא", "מאי", "קא", "מפסיד"]
def paragraph4 : List String := ["מהו", "דתימא", "בשר", "קדשי", "קדשים", "שנטמא", "אית", "ליה", "מצות", "שריפה", "לכהנים", "אימורי", "קדשים", "קלין", "איכא", "מצוה", "להפוכי", "בצינורא", "קמ\"ל", "דלא"]

def words : List String := paragraph3 ++ paragraph4
def context10ap2 : List String := ["אמר", "רבא", "הכל", "מודים", "שאם", "נהנה", "מבשר", "קדשי", "קדשים", "שנטמא", "(קודם", "זריקה)", "ומאימורי", "קדשים", "קלין", "לאחר", "שהעלן", "דפטור"]
inductive Remaining where
  | burn | turn
  deriving DecidableEq
def loss (countBurn countTurning : Bool) : Remaining → Bool
  | .burn => countBurn
  | .turn => countTurning
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context10ap2.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (r : Remaining) :
    (inPassage «rava» = true ∧
     (words.drop 1).take 3 = ["מאי", "קא", "מפסיד"]) ∧
    (((context10ap2.drop 6).take 12 = ["מבשר", "קדשי", "קדשים", "שנטמא", "(קודם", "זריקה)", "ומאימורי", "קדשים", "קלין", "לאחר", "שהעלן", "דפטור"]) ∧ (loss false false r = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (b t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 3 = ["מצות", "שריפה", "לכהנים"] ∧
     (words.drop 18).take 4 = ["איכא", "מצוה", "להפוכי", "בצינורא"] ∧
     (words.drop 22).take 2 = ["קמ\"ל", "דלא"]) ∧
    (((context10ap2.drop 6).take 12 = ["מבשר", "קדשי", "קדשים", "שנטמא", "(קודם", "זריקה)", "ומאימורי", "קדשים", "קלין", "לאחר", "שהעלן", "דפטור"]) ∧ (loss b t .burn = false ∧ loss b t .turn = false ↔ b = false ∧ t = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> cases t <;> decide

end Talmud.TheLossInTheTwoRemainingRites

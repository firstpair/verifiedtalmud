import VerifiedTalmud.Catalog
/-! 45a:1. In the proposed count each of two verbs adds a pair. Recovering the initial sizes from nine and seven gives five and three respectively. This describes the objection. The increments preserve any gap between the two initial counts. In particular the gap of two is unchanged. -/
namespace Talmud.YehudaAndShimonOnTwoAdditionalPairs
open Catalog

def words : List String := ["וי\"ו", "לא", "משמע", "ליה", "(מאי", "קאמר", "רחמנא", "המיוחדין", "שבשופטיך)", "אלא", "מעתה", "ויצאו", "שנים", "ומדדו", "שנים", "לר'", "יהודה", "הרי", "כאן", "תשעה", "לרבי", "שמעון", "הרי", "כאן", "שבעה"]

def enlarged (n : Nat) := n + 2 + 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 1 = ["יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 21).take 1 = ["שמעון"]) else
  false

theorem textualCase (y s : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 4 = ["ויצאו", "שנים", "ומדדו", "שנים"] ∧
     (words.drop 17).take 3 = ["הרי", "כאן", "תשעה"] ∧
     (words.drop 22).take 3 = ["הרי", "כאן", "שבעה"]) ∧
    (enlarged y = 9 ∧ enlarged s = 7 ↔ y = 5 ∧ s = 3) := by
  refine ⟨by decide, ?_⟩
  unfold enlarged
  omega

theorem consequence (y s k : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 5 = ["לר'", "יהודה", "הרי", "כאן", "תשעה"] ∧
     (words.drop 20).take 5 = ["לרבי", "שמעון", "הרי", "כאן", "שבעה"]) ∧
    (enlarged y = enlarged s + k ↔ y = s + k) := by
  refine ⟨by decide, ?_⟩
  unfold enlarged
  omega

end Talmud.YehudaAndShimonOnTwoAdditionalPairs

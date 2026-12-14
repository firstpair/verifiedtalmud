import VerifiedTalmud.Catalog
/-! 5b:10–13. Kinds are numbered 1 ox, 2 sheep, 3 goat; the flag records that the offspring has some of the mother’s signs. “But” limits the rule: an offspring with some of the mother’s signs is a firstborn. Rav Yehuda states the derivation as Rabbi Yosei HaGelili does. -/
namespace Talmud.FirstbornLikeItsMother
open Catalog

def paragraph10 : List String := ["מנא", "הני", "מילי", "אמר", "רב", "יהודה", "דאמר", "קרא", "(במדבר", "יח,", "יז)", "אך", "בכור", "שור", "שיהא", "הוא", "שור", "ובכורו", "שור", "בכור", "כשב", "שיהא", "הוא", "כשב", "ובכורו", "כשב", "בכור", "עז", "שיהא", "הוא", "עז", "ובכורו", "עז"]
def paragraph11 : List String := ["יכול", "אפי'", "יש", "בו", "מקצת", "סימנין", "ת\"ל", "אך", "חלק"]
def paragraph12 : List String := ["והא", "תנא", "פטר", "פטר", "קנסיב", "לה", "לפרה"]
def paragraph13 : List String := ["הוא", "דאמר", "כרבי", "יוסי", "הגלילי", "דתניא", "ר'", "יוסי", "הגלילי", "אומר", "אך", "בכור", "שור", "עד", "שיהא", "הוא", "שור", "ובכורו", "שור", "בכור", "כשב", "עד", "שיהא", "הוא", "כשב", "ובכורו", "כשב", "או", "בכור", "עז", "עד", "שיהא", "הוא", "עז", "ובכורו", "עז"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev firstbornHoly (motherKind childKind : Nat) (someSigns : Bool) : Bool := motherKind == childKind || someSigns

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 51).take 3 = ["כרבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 14).take 5 = ["שיהא", "הוא", "שור", "ובכורו", "שור"]) ∧
    (firstbornHoly 1 1 false = true ∧ firstbornHoly 2 3 false = false ∧ firstbornHoly 3 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 35).take 4 = ["יש", "בו", "מקצת", "סימנין"]) ∧
    (firstbornHoly 2 3 s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FirstbornLikeItsMother

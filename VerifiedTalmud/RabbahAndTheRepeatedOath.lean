import VerifiedTalmud.Catalog
/-! 44a:11–13. For one common formula followed by individual denials, compare one liability per addressee with a single collective liability. An empty list is assigned zero. Under the two counting rules, a difference of two liabilities determines the three addressees used in the quoted example. -/
namespace Talmud.RabbahAndTheRepeatedOath
open Catalog

def paragraph11 : List String := ["ואמר", "רבה", "ר\"ש", "היא", "דאמר", "עד", "שיאמר", "שבועה", "לכל", "אחד", "ואחד"]
def paragraph12 : List String := ["וכי", "תימא", "כולה", "ר'", "יהודה", "ובפרטי", "סבר", "לה", "כר\"ש", "ומי", "סבר", "לה"]
def paragraph13 : List String := ["והתניא", "זה", "הכלל", "כלל", "אינו", "חייב", "אלא", "אחת", "פרט", "חייב", "על", "כל", "אחת", "ואחת", "דברי", "ר\"מ", "רבי", "יהודה", "אומר", "שבועה", "לא", "לך", "לא", "לך", "לא", "לך", "חייב", "על", "כל", "אחת", "ואחת", "רא\"א", "לא", "לך", "לא", "לך", "לא", "לך", "ולא", "לך", "שבועה", "חייב", "על", "כל", "אחת", "ואחת", "ר'", "שמעון", "אומר", "לעולם", "אינו", "חייב", "עד", "שיאמר", "שבועה", "לכל", "אחד", "ואחד"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
def byList (n : Nat) := n
def byFormula (n : Nat) := min n 1

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 1 = ["ר\"ש"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 39).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 38).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 26).take 5 = ["כלל", "אינו", "חייב", "אלא", "אחת"] ∧
     (words.drop 31).take 6 = ["פרט", "חייב", "על", "כל", "אחת", "ואחת"] ∧
     (words.drop 7).take 4 = ["שבועה", "לכל", "אחד", "ואחד"]) ∧
    (byList n ≠ byFormula n ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold byList byFormula
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 42).take 7 = ["שבועה", "לא", "לך", "לא", "לך", "לא", "לך"] ∧
     (words.drop 72).take 9 = ["לעולם", "אינו", "חייב", "עד", "שיאמר", "שבועה", "לכל", "אחד", "ואחד"]) ∧
    (byList n - byFormula n = 2 ↔ n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold byList byFormula
  omega

end Talmud.RabbahAndTheRepeatedOath

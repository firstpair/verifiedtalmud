import VerifiedTalmud.Catalog
/-! 49a:2–4. First flag: the opinion is that of the majority; second: the minority opinion is supported by verses. Between one and many the halakha follows the many. The same flags. One might say Rabbi Meir’s reasoning is better, since the verses support him; the mishna teaches that the majority is followed even so. -/
namespace Talmud.MajorityDespiteTheVerses
open Catalog

def paragraph2 : List String := ["מפני", "שאמרו", "אפשר", "כו'", "הא", "תו", "למה", "לי", "הא", "תנא", "ליה", "רישא"]
def paragraph3 : List String := ["וכי", "תימא", "משום", "דקא", "בעי", "למסתמה", "כרבנן", "פשיטא", "יחיד", "ורבים", "הלכה", "כרבים"]
def paragraph4 : List String := ["מהו", "דתימא", "מסתברא", "טעמא", "דר\"מ", "דקא", "מסייע", "ליה", "קראי", "קמ\"ל", "ואיבעית", "אימא", "משום", "דקא", "בעי", "למתני", "כיוצא", "בו"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev followMajority (majority minoritySupported : Bool) : Bool := majority

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 28).take 1 = ["דר\"מ"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 19).take 5 = ["פשיטא", "יחיד", "ורבים", "הלכה", "כרבים"]) ∧
    (followMajority true s = true ∧ followMajority false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 29).take 4 = ["דקא", "מסייע", "ליה", "קראי"]) ∧
    (followMajority true true = true ∧ followMajority false true = false ∧ followMajority true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MajorityDespiteTheVerses

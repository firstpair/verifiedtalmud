import VerifiedTalmud.Catalog
/-! 16b:6–7. Count distinct derivative categories of one primary labor in the case discussed. Compare Rabbi Eliezer’s separate tally with the grouped clause attributed to Rabbi Akiva. A new category increases the separate tally unconditionally. The grouped count changes only for the first category. -/
namespace Talmud.EliezerDerivativeCounts
open Catalog

def paragraph6 : List String := ["מני", "הא", "אילימא", "ר\"א", "אימא", "סיפא", "העושה", "מלאכות", "הרבה", "מעין", "מלאכה", "אחת", "אין", "חייב", "אלא", "אחת", "ואי", "ר\"א", "חייב", "על", "כל", "ולדי", "מלאכות", "כמלאכות"]
def paragraph7 : List String := ["אלא", "פשיטא", "ר\"ע", "היא", "וש\"מ", "שגגת", "שבת", "וזדון", "מלאכות", "פשיטא", "ליה", "דימים", "שבינתיים", "הויין", "ידיעה", "לחלק"]

def words : List String := paragraph6 ++ paragraph7
def grouped (n : Nat) := if n = 0 then 0 else 1
def liabilities (p : Person) (n : Nat) := if p = «rabbi-eliezer-b-hyrcanus» then n else grouped n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 1 = ["ר\"א"]) else
  if p = «rabbi-akiva» then decide ((words.drop 26).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 10 = ["העושה", "מלאכות", "הרבה", "מעין", "מלאכה", "אחת", "אין", "חייב", "אלא", "אחת"] ∧
     (words.drop 18).take 6 = ["חייב", "על", "כל", "ולדי", "מלאכות", "כמלאכות"]) ∧
    (liabilities «rabbi-eliezer-b-hyrcanus» n ≠ liabilities «rabbi-akiva» n ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  change n ≠ grouped n ↔ 2 ≤ n
  unfold grouped
  split <;> omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 24).take 4 = ["אלא", "פשיטא", "ר\"ע", "היא"]) ∧
    ((liabilities «rabbi-eliezer-b-hyrcanus» n < liabilities «rabbi-eliezer-b-hyrcanus» (n+1) ∧ liabilities «rabbi-akiva» n < liabilities «rabbi-akiva» (n+1)) ↔ n = 0) := by
  refine ⟨by decide, ?_⟩
  change (n < n + 1 ∧ grouped n < grouped (n+1)) ↔ n = 0
  unfold grouped
  split <;> split <;> omega

end Talmud.EliezerDerivativeCounts

import VerifiedTalmud.Catalog
/-! 75b:4. The two channels may have different sizes. Compare the numerical tests alone. Exactly one must exceed its own halfway point. Use commensurate units to compare the sum with the combined halfway point. The converse implication is not assumed. -/
namespace Talmud.MosesTwoMajorities
open Catalog

def words : List String := ["ותניא", "רבי", "אומר", "(דברים", "יב,", "כא)", "וזבחת", "כאשר", "צויתיך", "מלמד", "שנצטוה", "משה", "על", "הושט", "ועל", "הקנה", "על", "רוב", "אחד", "בעוף", "ועל", "רוב", "שנים", "בבהמה", "אלא", "מה", "תלמוד", "לומר", "שטוח", "מלמד", "שירד", "להם", "משטיחין", "משטיחין"]

abbrev majority (part total : Nat) := total < 2 * part

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 11).take 1 = ["משה"]) else
  if p = «rabi» then decide ((words.drop 1).take 1 = ["רבי"]) else
  false

theorem textualCase (a b m n : Nat) :
    (inPassage «moses» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 10).take 2 = ["שנצטוה", "משה"] ∧
     (words.drop 16).take 8 = ["על", "רוב", "אחד", "בעוף", "ועל", "רוב", "שנים", "בבהמה"]) ∧
    (((majority a m ∨ majority b n) ∧ ¬ (majority a m ∧ majority b n)) ↔ ((m < a+a ∧ b+b ≤ n) ∨ (a+a ≤ m ∧ n < b+b))) := by
  refine ⟨by decide, ?_⟩
  unfold majority
  omega

theorem consequence (a b m n : Nat) :
    (inPassage «moses» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 12).take 4 = ["על", "הושט", "ועל", "הקנה"] ∧
     (words.drop 20).take 4 = ["ועל", "רוב", "שנים", "בבהמה"]) ∧
    (majority a m → majority b n → majority (a+b) (m+n)) := by
  refine ⟨by decide, ?_⟩
  unfold majority
  omega

end Talmud.MosesTwoMajorities

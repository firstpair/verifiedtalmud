import VerifiedTalmud.Catalog
/-! 44b:1–2. Reish Lakish: the verse includes a girl conceived before her mother’s conversion and born after it. Code 3 is death with lashes and fine, 1 death alone, 0 none. The first flag marks conception in holiness, the second birth in holiness. She is included for death and not for the fine or lashes, which remain for a girl both conceived and born in holiness. The flag marks conception in holiness. -/
namespace Talmud.ConceivedOutsideHolinessBornWithin
open Catalog

def paragraph1 : List String := ["גמ׳", "מנא", "הני", "מילי", "אמר", "ר\"ל", "דאמר", "קרא", "(דברים", "כב,", "כא)", "ומתה", "לרבות", "הורתה", "שלא", "בקדושה", "ולידתה", "בקדושה"]
def paragraph2 : List String := ["אי", "הכי", "מילקא", "נמי", "נילקי", "ומאה", "סלע", "נמי", "לשלם", "אמר", "קרא", "ומתה", "למיתה", "נתרבתה", "ולא", "לקנס", "ואימא", "לרבות", "הורתה", "ולידתה", "בקדושה", "ההיא", "ישראלית", "מעלייתא", "היא"]

def words : List String := paragraph1 ++ paragraph2
abbrev penalty (conceivedHoly bornHoly : Bool) : Nat := if bornHoly then (if conceivedHoly then 3 else 1) else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 1 = ["ר\"ל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 12).take 6 = ["לרבות", "הורתה", "שלא", "בקדושה", "ולידתה", "בקדושה"]) ∧
    (penalty c true ≥ 1) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 30).take 4 = ["למיתה", "נתרבתה", "ולא", "לקנס"]) ∧
    (penalty false true = 1 ∧ penalty true true = 3) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ConceivedOutsideHolinessBornWithin

import VerifiedTalmud.Catalog
/-! 3a:1–2. Lest she become a deserted wife, the Sages were lenient and required one witness instead of two. With one witness the husband can come and contest the bill; with two he cannot. -/
namespace Talmud.OneWitnessLeniencyOrStringency
open Catalog

def paragraph1 : List String := ["משום", "עיגונא", "אקילו", "בה", "רבנן"]
def paragraph2 : List String := ["האי", "קולא", "הוא", "חומרא", "הוא", "דאי", "מצרכת", "ליה", "תרי", "לא", "אתי", "בעל", "מערער", "ופסיל", "ליה", "חד", "אתי", "בעל", "ומערער", "ופסיל", "ליה"]

def words : List String := paragraph1 ++ paragraph2
abbrev required (lenient : Bool) : Nat := if lenient then 1 else 2
abbrev challengeable (witnesses : Nat) : Bool := witnesses < 2

theorem textualCase  :
    ((words.drop 0).take 5 = ["משום", "עיגונא", "אקילו", "בה", "רבנן"]) ∧
    (required true = 1 ∧ required false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 6 = ["חד", "אתי", "בעל", "ומערער", "ופסיל", "ליה"]) ∧
    (challengeable (required true) = true ∧ challengeable (required false) = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneWitnessLeniencyOrStringency

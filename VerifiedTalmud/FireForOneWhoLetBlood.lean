import VerifiedTalmud.Catalog
/-! 79b:15–16. They inferred a fire only for a woman after childbirth and only in the rainy season; the flags mark these two conditions. Rav Ḥiyya bar Avin reports from Shmuel that a fire is built for him on Shabbat even in the season of Tammuz; the season flag has no effect. -/
namespace Talmud.FireForOneWhoLetBlood
open Catalog

def paragraph15 : List String := ["סבור", "מינה", "לחיה", "אין", "לחולה", "לא", "בימות", "הגשמים", "אין", "בימות", "החמה", "לא"]
def paragraph16 : List String := ["איתמר", "אמר", "רב", "חייא", "בר", "אבין", "אמר", "שמואל", "הקיז", "דם", "ונצטנן", "עושין", "לו", "מדורה", "בשבת", "ואפילו", "בתקופת", "תמוז"]

def words : List String := paragraph15 ++ paragraph16
abbrev firstInference (childbirth rainySeason : Bool) : Bool := childbirth && rainySeason
abbrev fireForBled (bledAndCold summer : Bool) : Bool := bledAndCold

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((words.drop 14).take 4 = ["רב", "חייא", "בר", "אבין"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 19).take 1 = ["שמואל"]) else
  false

theorem textualCase (c r : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 4 = ["לחיה", "אין", "לחולה", "לא"]) ∧
    (firstInference c r = true ↔ c = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 27).take 3 = ["ואפילו", "בתקופת", "תמוז"]) ∧
    (fireForBled true s = true ∧ fireForBled false s = false ∧ fireForBled true s = fireForBled true (!s)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FireForOneWhoLetBlood

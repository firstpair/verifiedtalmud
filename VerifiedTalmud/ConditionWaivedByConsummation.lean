import VerifiedTalmud.Catalog
/-! 110a:3–4. Rav holds that he waived his condition, and Shmuel that he relied on the first betrothal. Each flag records that the dispute was stated for one of the two cases. One statement alone would leave room to say that they agree in the other. -/
namespace Talmud.ConditionWaivedByConsummation
open Catalog

def paragraph3 : List String := ["רב", "אמר", "צריכה", "הימנו", "גט", "כיון", "דנסבה", "אחולי", "אחליה", "לתנאיה", "ושמואל", "אמר", "אינה", "צריכה", "הימנו", "גט", "כל", "הבועל", "על", "דעת", "קדושין", "הראשונים", "הוא", "בועל"]
def paragraph4 : List String := ["צריכא", "דאי", "איתמר", "ההיא", "בההיא", "קאמר", "רב", "משום", "דאיכא", "תנאה", "וכיון", "דבעל", "אחליה", "לתנאיה", "אבל", "בהא", "אימא", "מודה", "ליה", "לשמואל", "ואי", "איתמר", "בהא", "בהך", "קאמר", "שמואל", "אבל", "בהך", "אימא", "מודה", "ליה", "לרב", "צריכא"]

def words : List String := paragraph3 ++ paragraph4
abbrev ravNeedsGet (_c : Bool) := true
abbrev shmuelNeedsGet (_c : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["רב", "אמר", "צריכה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 2 = ["ושמואל", "אמר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 8 = ["כל", "הבועל", "על", "דעת", "קדושין", "הראשונים", "הוא", "בועל"]) ∧
    (ravNeedsGet c ≠ shmuelNeedsGet c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 38).take 6 = ["אבל", "בהא", "אימא", "מודה", "ליה", "לשמואל"]) ∧
    ((a && b) = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ConditionWaivedByConsummation

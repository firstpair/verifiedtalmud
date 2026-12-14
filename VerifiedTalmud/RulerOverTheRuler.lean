import VerifiedTalmud.Catalog
/-! 16b:22–23. The second flag records that a righteous person annulled it. Count the verse about the ruler and the verse about David’s mighty deeds. -/
namespace Talmud.RulerOverTheRuler
open Catalog

def paragraph22 : List String := ["(שמואל", "ב", "כג,", "ג)", "אמר", "אלהי", "ישראל", "לי", "דבר", "צור", "ישראל", "מושל", "באדם", "צדיק", "מושל", "יראת", "אלהים", "מאי", "קאמר", "א\"ר", "אבהו", "ה\"ק", "אמר", "אלהי", "ישראל", "לי", "דבר", "צור", "ישראל", "אני", "מושל", "באדם", "מי", "מושל", "בי", "צדיק", "שאני", "גוזר", "גזרה", "ומבטלה"]
def paragraph23 : List String := ["(שמואל", "ב", "כג,", "ח)", "אלה", "שמות", "הגבורים", "אשר", "לדוד", "יושב", "בשבת", "וגו'", "מאי", "קאמר", "א\"ר", "אבהו", "ה\"ק", "ואלה", "שמות", "גבורותיו", "של", "דוד"]

def words : List String := paragraph22 ++ paragraph23
abbrev stands (decreed annulled : Bool) := decreed && !annulled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 20).take 1 = ["אבהו"]) else
  if p = «king-david» then decide ((words.drop 48).take 1 = ["לדוד"]) else
  false

theorem textualCase (d a : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 36).take 4 = ["שאני", "גוזר", "גזרה", "ומבטלה"]) ∧
    (stands d a = true ↔ d = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 57).take 5 = ["ואלה", "שמות", "גבורותיו", "של", "דוד"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RulerOverTheRuler

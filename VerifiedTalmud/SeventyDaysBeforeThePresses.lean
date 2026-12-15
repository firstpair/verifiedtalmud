import VerifiedTalmud.Catalog
/-! 25b:16–17. They are trusted seventy days before the winepress season; Abaye learns that a sharecropper must prepare the barrels seventy days before the press. daysBefore counts days before the season. From Modi’im inward the potter is trusted; once he leaves he is not. The first flag is that the potter is inside Modi’im; the second that he has not gone out. -/
namespace Talmud.SeventyDaysBeforeThePresses
open Catalog

def paragraph16 : List String := ["קודם", "לגיתות", "שבעים", "יום:", "אמר", "אביי", "שמע", "מינה", "דינא", "הוא", "דעילויה", "אריסא", "למיטרח", "אגולפי", "שבעים", "יומין", "מקמי", "מעצרתא:"]
def paragraph17 : List String := ["מתני׳", "מן", "המודיעים", "ולפנים", "נאמנין", "על", "כלי", "חרס", "מן", "המודיעים", "ולחוץ", "אין", "נאמנין", "כיצד", "הקדר", "שהוא", "מוכר", "הקדרות", "נכנס", "לפנים", "מן", "המודיעים", "הוא", "הקדר", "והן", "הקדרות", "והן", "הלוקחין", "נאמן", "יצא", "אינו", "נאמן:"]

def words : List String := paragraph16 ++ paragraph17
abbrev credible (daysBefore : Nat) : Bool := decide (daysBefore ≤ 70)
abbrev potterCredible (insideModiim stayedInside : Bool) : Bool := insideModiim && stayedInside

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 4).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 3 = ["קודם", "לגיתות", "שבעים"]) ∧
    (credible 70 = true ∧ credible (71 + n) = false) := by
  refine ⟨by decide, ?_⟩
  simp [credible]
  omega

theorem consequence (i : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 19).take 7 = ["מן", "המודיעים", "ולפנים", "נאמנין", "על", "כלי", "חרס"]) ∧
    (potterCredible true true = true ∧ potterCredible i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.SeventyDaysBeforeThePresses

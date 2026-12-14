import VerifiedTalmud.Catalog
/-! 80b:2–4. The reply about the governor of Bashkar is that he belongs to the same kingdom. Rabba, to whom the question was sent, is not linked. Dating by a town guard is a slight to the kingdom; dating by the governor is to its credit. -/
namespace Talmud.DatedByALocalOfficial
open Catalog

def paragraph2 : List String := ["ההוא", "גיטא", "דהוה", "כתיב", "ביה", "לשם", "איסטנדרא", "דבשכר", "שלחה", "רב", "נחמן", "בר", "רב", "חסדא", "לקמיה", "דרבה", "כי", "האי", "גוונא", "מאי"]
def paragraph3 : List String := ["שלח", "ליה", "בהא", "אפילו", "ר\"מ", "מודי", "מאי", "טעמא", "מאותה", "מלכות", "הוא"]
def paragraph4 : List String := ["ומאי", "שנא", "מסנטר", "שבעיר", "התם", "זילא", "להו", "מילתא", "הכא", "שביחא", "להו", "מילתא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev accepted (sameKingdom honorable : Bool) := sameKingdom && honorable

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-hisda» then decide ((words.drop 10).take 4 = ["נחמן", "בר", "רב", "חסדא"]) else
  false

theorem textualCase (k h : Bool) :
    (inPassage «rav-nahman-b-hisda» = true ∧
     (words.drop 28).take 3 = ["מאותה", "מלכות", "הוא"]) ∧
    (accepted k h = true ↔ k = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-nahman-b-hisda» = true ∧
     (words.drop 35).take 8 = ["התם", "זילא", "להו", "מילתא", "הכא", "שביחא", "להו", "מילתא"]) ∧
    (accepted true h = false ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.DatedByALocalOfficial

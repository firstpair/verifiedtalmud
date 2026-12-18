import VerifiedTalmud.Catalog
/-! 55b:1–4. Assume the initial-stage rule for ordinary prohibitions as the base. The positive-command route additionally uses the analogy of entering. Flags track available premises. Use the common starting rule and vary the two verbal analogies separately. Entering supports levirate acquisition and taking supports ordinary betrothal. -/
namespace Talmud.EnteringAndTakingAsDistinctAnalogies
open Catalog

def paragraph1 : List String := ["אתיא", "ביאה", "ביאה"]
def paragraph2 : List String := ["יבמה", "לשוק", "מנלן", "אי", "למאן", "דאמר", "לאו", "לאו", "אי", "למאן", "דאמר", "עשה", "עשה"]
def paragraph3 : List String := ["אלא", "יבמה", "ליבם", "מנלן", "אתיא", "ביאה", "ביאה"]
def paragraph4 : List String := ["אשה", "לבעלה", "מנלן", "אתיא", "קיחה", "קיחה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev outside1979 (base entering positive : Bool) := base && (!positive || entering)
abbrev acquisition1979 (base entering taking levirate : Bool) := base && (if levirate then entering else taking)

theorem textualCase (b e : Bool) :
    ((words.drop 0).take 3 = ["אתיא", "ביאה", "ביאה"] ∧
     (words.drop 3).take 13 = ["יבמה", "לשוק", "מנלן", "אי", "למאן", "דאמר", "לאו", "לאו", "אי", "למאן", "דאמר", "עשה", "עשה"]) ∧
    (outside1979 b e false ≠ outside1979 b e true ↔ b = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

theorem consequence (b e t : Bool) :
    ((words.drop 16).take 7 = ["אלא", "יבמה", "ליבם", "מנלן", "אתיא", "ביאה", "ביאה"] ∧
     (words.drop 23).take 6 = ["אשה", "לבעלה", "מנלן", "אתיא", "קיחה", "קיחה"]) ∧
    (acquisition1979 b e t true ≠ acquisition1979 b e t false ↔ b = true ∧ e ≠ t) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> cases t <;> decide

end Talmud.EnteringAndTakingAsDistinctAnalogies

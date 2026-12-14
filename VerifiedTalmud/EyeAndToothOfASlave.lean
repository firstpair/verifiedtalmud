import VerifiedTalmud.Catalog
/-! 74b:1–2. The first flag marks a blinded eye, the second a knocked-out tooth. Either one frees him. Abaye: “for his eye” and not for his eye and tooth together, so he goes free once and is paid for the second injury. -/
namespace Talmud.EyeAndToothOfASlave
open Catalog

def paragraph1 : List String := ["ניפוק", "בעינו", "הפיל", "את", "שינו", "ניפוק", "בשינו", "סימא", "את", "עינו", "והפיל", "את", "שינו", "ניפוק", "בעינו", "ושינו"]
def paragraph2 : List String := ["אמר", "אביי", "עליך", "אמר", "קרא", "(שמות", "כא,", "כו)", "תחת", "עינו", "ולא", "תחת", "עינו", "ושינו", "תחת", "שינו", "ולא", "תחת", "שינו", "ועינו"]

def words : List String := paragraph1 ++ paragraph2
abbrev releases (eye tooth : Bool) : Nat := if eye || tooth then 1 else 0
abbrev compensated (eye tooth : Bool) : Nat := if eye && tooth then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 16).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (e t : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 7).take 6 = ["סימא", "את", "עינו", "והפיל", "את", "שינו"]) ∧
    (releases e t = 1 ↔ (e = true ∨ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases t <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 24).take 6 = ["תחת", "עינו", "ולא", "תחת", "עינו", "ושינו"]) ∧
    (releases true true = 1 ∧ compensated true true = 1 ∧ compensated true false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EyeAndToothOfASlave

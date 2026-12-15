import VerifiedTalmud.Catalog
/-! 8b:3. The flags mark concern for rumors and for the honor of the first judges. On Abaye’s account everyone accepts the concern for rumors, so both concerns stand exactly when the second does. The first flag marks a warning given without specifying the punishment, the second that the shared concerns apply. Abaye places the dispute in the case of an unspecified warning. -/
namespace Talmud.RumorsAndTheHonorOfTheFirstJudges
open Catalog

def words : List String := ["אביי", "אמר", "דכולי", "עלמא", "חיישינן", "ללעז", "ומשום", "כבודן", "של", "ראשונים", "הכא", "במאי", "עסקינן", "כגון", "דאתרו", "בה", "סתם"]

abbrev bothConcerns (rumor firstJudgesHonor : Bool) : Bool := rumor && firstJudgesHonor
abbrev disputed (genericWarning concernsShared : Bool) : Bool := genericWarning && concernsShared

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 8 = ["דכולי", "עלמא", "חיישינן", "ללעז", "ומשום", "כבודן", "של", "ראשונים"]) ∧
    (bothConcerns true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (g : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 13).take 4 = ["כגון", "דאתרו", "בה", "סתם"]) ∧
    (disputed g true = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.RumorsAndTheHonorOfTheFirstJudges

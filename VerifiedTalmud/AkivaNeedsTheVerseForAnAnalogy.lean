import VerifiedTalmud.Catalog
/-! 107a:17. The first flag marks that the verse is needed for a verbal analogy, the second that it is otherwise available. Rabbi Akiva needs it for the analogy, so it is not the source. No: it is needed for the verbal analogy. -/
namespace Talmud.AkivaNeedsTheVerseForAnAnalogy
open Catalog

def words : List String := ["ורבי", "עקיבא", "אמר", "לך", "ההוא", "מיבעי", "ליה", "לגזירה", "שוה"]

abbrev usedForSource (neededForAnalogy available : Bool) : Bool := available && !neededForAnalogy

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 1).take 1 = ["עקיבא"]) else
  false

theorem textualCase (n a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 5 = ["ההוא", "מיבעי", "ליה", "לגזירה", "שוה"]) ∧
    (usedForSource n a = true ↔ n = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 4 = ["ורבי", "עקיבא", "אמר", "לך"]) ∧
    (usedForSource true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivaNeedsTheVerseForAnAnalogy

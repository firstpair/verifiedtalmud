import VerifiedTalmud.Catalog
/-! 3b:28. The Torah says such a one, who gathers demons, is stoned as a necromancer. The first flag is that he gathers demons; the second that he is in the category of necromancer. Abaye objected to Rava. -/
namespace Talmud.CharmerOfDemonsIsStoned
open Catalog

def words : List String := ["א\"ל", "אביי", "א\"כ", "היינו", "חובר", "חבר", "א\"ל", "התורה", "אמרה", "חובר", "חבר", "כגון", "זה", "בסקילה", "ואלא", "חובר", "חבר", "דבלאו", "הדין", "הוא"]

abbrev stoned (gathersDemons necromancer : Bool) : Bool := gathersDemons && necromancer
abbrev objector : Person := «abaye»

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 7).take 7 = ["התורה", "אמרה", "חובר", "חבר", "כגון", "זה", "בסקילה"]) ∧
    (stoned true true = true ∧ stoned g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 6 = ["א\"ל", "אביי", "א\"כ", "היינו", "חובר", "חבר"]) ∧
    (objector = «abaye» ∧ stoned true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CharmerOfDemonsIsStoned

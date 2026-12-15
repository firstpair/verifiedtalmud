import VerifiedTalmud.Catalog
/-! 9b:13–16. The ordered flags mark a new animal and a new type of sanctity. Each simplification changes exactly one of these. Exhibit two policies satisfying Rabbi Avin’s conditional premise and differing on the unresolved case. Neither is adopted as law. -/
namespace Talmud.AvinsUnresolvedSecondFifth
open Catalog

def paragraph13 : List String := ["בעי", "רבי", "אבין", "הפריש", "אשם", "להתכפר", "בו", "והומם", "והוסיף", "עליו", "חומש", "וחללו", "חבירו", "ונתכפר", "באשם", "אחר", "וניתק", "זה", "לעולה", "מהו", "שיוסיף", "עליו", "חומש"]
def paragraph14 : List String := ["אמר", "אביי", "מאי", "קא", "מיבעיא", "ליה", "אי", "שני", "גופין", "וקדושה", "אחת", "קא", "מיבעיא", "ליה", "תיבעי", "ליה", "בלא", "נתכפר"]
def paragraph15 : List String := ["אי", "שתי", "קדושות", "וגוף", "אחד", "קא", "מיבעיא", "ליה", "תיבעי", "בלא", "הומם"]
def paragraph16 : List String := ["ורבי", "אבין", "חדא", "מגו", "חדא", "קמיבעיא", "ליה", "אם", "תימצא", "לומר", "שני", "גופין", "וקדושה", "אחת", "לא", "משום", "דבההיא", "קדושה", "איתוסף", "בה", "חדא", "זימנא", "חומש", "שני", "גופין", "ושתי", "קדושות", "מאי", "תיקו"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev physical (changedBody changedSanctity : Bool) := changedBody && !changedSanctity
abbrev combined (changedBody changedSanctity : Bool) := changedBody && changedSanctity

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 1).take 2 = ["רבי", "אבין"]) else
  if p = «abaye» then decide ((words.drop 24).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 23).take 6 = ["אמר", "אביי", "מאי", "קא", "מיבעיא", "ליה"] ∧
     (words.drop 41).take 5 = ["אי", "שתי", "קדושות", "וגוף", "אחד"]) ∧
    (physical true false = true ∧ physical false true = false ∧ combined true false = false ∧ combined false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 59).take 8 = ["אם", "תימצא", "לומר", "שני", "גופין", "וקדושה", "אחת", "לא"] ∧
     (words.drop 75).take 6 = ["שני", "גופין", "ושתי", "קדושות", "מאי", "תיקו"]) ∧
    (∃ f g : Bool → Bool → Bool, f true false = false ∧ g true false = false ∧ f true true ≠ g true true) := by
  refine ⟨by decide, ?_⟩
  exact ⟨combined, fun _ _ => false, rfl, rfl, by decide⟩

end Talmud.AvinsUnresolvedSecondFifth

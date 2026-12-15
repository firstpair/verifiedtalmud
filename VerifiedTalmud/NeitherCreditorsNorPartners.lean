import VerifiedTalmud.Catalog
/-! 36a:13–14. First flag: Rabbi Yishmael’s view that the injured owners are creditors; second: Rabbi Akiva’s view that they become partners in the ox. The mishna follows neither. The flag is the creditors view. If they are creditors, the last one gored gains, so the mishna would have said “the last one gains”. -/
namespace Talmud.NeitherCreditorsNorPartners
open Catalog

def paragraph13 : List String := ["גמ׳", "מתניתין", "מני", "דלא", "כר'", "ישמעאל", "ודלא", "כר'", "עקיבא"]
def paragraph14 : List String := ["אי", "כר'", "ישמעאל", "דאמר", "בעלי", "חובות", "נינהו", "האי", "אחרון", "אחרון", "נשכר", "ראשון", "ראשון", "נשכר", "מבעי", "ליה", "אי", "כר'", "עקיבא", "דאמר", "תורא", "דשותפי", "הוא", "האי", "יש", "בו", "מותר"]

def words : List String := paragraph13 ++ paragraph14
abbrev lastGains (creditorsView : Bool) : Bool := creditorsView
abbrev mishnaFits (creditorsView partnersView : Bool) : Bool := !creditorsView && !partnersView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 5).take 1 = ["ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 8).take 1 = ["עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 8 = ["מתניתין", "מני", "דלא", "כר'", "ישמעאל", "ודלא", "כר'", "עקיבא"]) ∧
    (mishnaFits false false = true ∧ mishnaFits true false = false ∧ mishnaFits false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 13).take 7 = ["בעלי", "חובות", "נינהו", "האי", "אחרון", "אחרון", "נשכר"]) ∧
    (lastGains true = true ∧ mishnaFits true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.NeitherCreditorsNorPartners

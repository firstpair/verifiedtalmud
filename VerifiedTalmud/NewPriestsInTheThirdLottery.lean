import VerifiedTalmud.Catalog
/-! 26a:2–3. Track prior performance of the relevant service. The incense lottery is limited to newcomers and the fourth admits both groups. Rabbi Ḥanina gives enrichment as the rationale. Once the winner performs the service the prior-service flag persists at later drawings. -/
namespace Talmud.NewPriestsInTheThirdLottery
open Catalog

def paragraph2 : List String := ["מתני׳", "הפייס", "השלישי", "חדשים", "לקטרת", "באו", "והפיסו", "והרביעי", "חדשים", "עם", "ישנים", "מי", "מעלה", "אברים", "מן", "הכבש", "למזבח"]
def paragraph3 : List String := ["גמ׳", "תנא", "מעולם", "לא", "שנה", "אדם", "בה", "מ\"ט", "א\"ר", "חנינא", "מפני", "שמעשרת"]

def words : List String := paragraph2 ++ paragraph3
abbrev eligible (incense served : Bool) := !incense || !served
abbrev afterWin (won served : Bool) := won || served

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 25).take 2 = ["א\"ר", "חנינא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 1).take 6 = ["הפייס", "השלישי", "חדשים", "לקטרת", "באו", "והפיסו"] ∧
     (words.drop 7).take 4 = ["והרביעי", "חדשים", "עם", "ישנים"]) ∧
    (eligible true s ≠ eligible false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 19).take 5 = ["מעולם", "לא", "שנה", "אדם", "בה"] ∧
     (words.drop 25).take 4 = ["א\"ר", "חנינא", "מפני", "שמעשרת"]) ∧
    (eligible true (afterWin true s) = false ∧ eligible true (afterWin s true) = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NewPriestsInTheThirdLottery

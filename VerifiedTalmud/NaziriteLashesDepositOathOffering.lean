import VerifiedTalmud.Catalog
/-! 37a:8–9. The flags mark that the case is an impure nazirite and that he was warned. Lashes require a warning, so the baraita speaks of a warned offender. The flags mark that the offender is an impure nazirite and that he swore falsely on a deposit. The deposit oath is not discharged by lashes and needs an offering; the nazirite too brings an offering, so that his naziriteship can begin again in purity. No catalog person is named in these paragraphs; Rav Kahana appears only in the English. -/
namespace Talmud.NaziriteLashesDepositOathOffering
open Catalog

def paragraph8 : List String := ["ת\"ש", "לא", "אם", "אמרת", "בנזיר", "טמא", "שכן", "לוקה", "תאמר", "בשבועת", "הפקדון", "שאינו", "לוקה", "מדקאמר", "לוקה", "מכלל", "דאתרו", "ביה", "וקאמר", "תאמר", "בשבועת", "הפקדון", "שאינו", "לוקה", "אבל", "קרבן", "מייתי"]
def paragraph9 : List String := ["מאי", "אינו", "לוקה", "דאינו", "נפטר", "במלקות", "מכלל", "דנזיר", "טמא", "נפטר", "במלקות", "הא", "קרבן", "כתיב", "ביה", "התם", "דמייתי", "קרבן", "כי", "היכי", "דתיחול", "עליה", "נזירות", "בטהרה"]

def words : List String := paragraph8 ++ paragraph9
abbrev lashed (impureNazir warned : Bool) : Bool := impureNazir && warned
abbrev offeringFor (impureNazir depositOath : Bool) : Bool := impureNazir || depositOath

theorem textualCase (n w : Bool) :
    ((words.drop 13).take 5 = ["מדקאמר", "לוקה", "מכלל", "דאתרו", "ביה"]) ∧
    (lashed n w = true ↔ n = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases w <;> decide

theorem consequence (n d : Bool) :
    ((words.drop 30).take 3 = ["דאינו", "נפטר", "במלקות"]) ∧
    (offeringFor n d = false ↔ n = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases d <;> decide

end Talmud.NaziriteLashesDepositOathOffering

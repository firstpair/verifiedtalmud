import VerifiedTalmud.Catalog
/-! 55a:10–11. He asks about one who performs the initial stage of homosexual intercourse on himself. Without such an act there is no liability at all. The first flag is that intercourse with a flaccid organ is punishable; the second that he acted on himself. It can occur only with a flaccid organ; whoever holds that this is punishable makes him liable twice, as the one who lies and the one lain with, and whoever exempts it exempts him here. -/
namespace Talmud.InitialStageOnHimself
open Catalog

def paragraph10 : List String := ["בעא", "מיניה", "רב", "אחדבוי", "בר", "אמי", "מרב", "ששת", "המערה", "בעצמו", "מהו", "אמר", "ליה", "קבסתן"]
def paragraph11 : List String := ["אמר", "רב", "אשי", "מאי", "תיבעי", "לך", "בקושי", "לא", "משכחת", "לה", "כי", "משכחת", "לה", "במשמש", "מת", "למאן", "דאמר", "משמש", "מת", "בעריות", "פטור", "הכא", "פטור", "ולמאן", "דאמר", "חייב", "הכא", "מיחייב", "תרתי", "מיחייב", "אשוכב", "ומיחייב", "אנשכב"]

def words : List String := paragraph10 ++ paragraph11
abbrev liabilities (deadLiable selfAct : Bool) : Nat := if deadLiable && selfAct then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-achadvoi-b-ami» then decide ((words.drop 2).take 4 = ["רב", "אחדבוי", "בר", "אמי"]) else
  if p = «rav-sheshet» then decide ((words.drop 6).take 2 = ["מרב", "ששת"]) else
  if p = «rav-ashi» then decide ((words.drop 14).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-achadvoi-b-ami» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 8).take 3 = ["המערה", "בעצמו", "מהו"]) ∧
    (liabilities d false = 0) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-achadvoi-b-ami» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 41).take 6 = ["מיחייב", "תרתי", "מיחייב", "אשוכב", "ומיחייב", "אנשכב"]) ∧
    (liabilities true s = (if s then 2 else 0) ∧ liabilities false s = 0) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.InitialStageOnHimself

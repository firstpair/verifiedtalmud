import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 50a:11. DISPUTE In Abaye’s objection distinguish the two classes of lost communal offerings for which replacements were designated. -/
namespace Talmud.CommunalLossReplacement
open Catalog

inductive Group where | atonement | idolatry deriving DecidableEq
inductive Path where | death | grazeAndSell deriving DecidableEq
def fate (p : Person) (_ : Group) : Path := if p = «rabbi-yehudah-b-ilai» then .death else .grazeAndSell

def attribution11 : List String := ["איתיביה", "אביי", "פר", "ושעיר", "של", "יום", "הכפורים", "שאבדו", "והפריש", "אחרים", "תחתיהן", "כולם", "ימותו", "וכן", "שעירי", "עבודת", "כוכבים", "שאבדו", "והפריש", "אחרים", "תחתיהן", "כולם", "ימותו", "דברי", "רבי", "יהודה", "רבי", "(אליעזר)", "ורבי", "שמעון", "אומרים", "ירעו", "עד", "שיסתאבו", "וימכרו", "ויפלו", "דמיהן", "לנדבה", "שאין", "חטאת", "צבור", "מתה"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution11.drop 1).take 1 = ["אביי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution11.drop 26).take 2 = ["רבי", "(אליעזר)"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((attribution11.drop 27).take 3 = ["(אליעזר)", "ורבי", "שמעון"]) else
  false

theorem across (a b : Group) : (participant «abaye» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-elazar-b-shamua» = true) ∧
    (fate «rabbi-yehudah-b-ilai» a ≠ fate «shimon-bar-yochai» b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem uniform (a b : Group) :
    (participant «abaye» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-elazar-b-shamua» = true) ∧
    (fate «rabbi-yehudah-b-ilai» a = fate «rabbi-yehudah-b-ilai» b ∧ fate «shimon-bar-yochai» a = fate «shimon-bar-yochai» b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.CommunalLossReplacement

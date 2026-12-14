import VerifiedTalmud.Catalog
/-! 11b:1. Outcomes: 0 left to die, 1 left to graze until blemished, sold and their price given to free-will offerings. The flags are Rabbi Yehuda’s view and that the offering is communal. Rabbi Yehuda: all die. Rabbi Elazar and Rabbi Shimon (not linked: the paragraph does not settle which Rabbi Elazar or Rabbi Shimon) say they graze, since a communal sin offering is never left to die. -/
namespace Talmud.LostGoatsForIdolatry
open Catalog

def words : List String := ["וכן", "שעירי", "ע\"ז", "שאבדו", "והפריש", "אחרים", "תחתיהן", "כולן", "ימותו", "דברי", "ר'", "יהודה", "ר'", "אלעזר", "ור'", "שמעון", "אומרים", "ירעו", "עד", "שיסתאבו", "וימכרו", "ויפלו", "דמיהן", "לנדבה", "שאין", "חטאת", "צבור", "מתה"]

abbrev outcome (yehuda communal : Bool) : Nat := if yehuda then 0 else if communal then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 3 = ["דברי", "ר'", "יהודה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 2 = ["כולן", "ימותו"]) ∧
    (outcome true c = 0) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 4 = ["שאין", "חטאת", "צבור", "מתה"]) ∧
    (outcome false true = 1 ∧ outcome false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LostGoatsForIdolatry

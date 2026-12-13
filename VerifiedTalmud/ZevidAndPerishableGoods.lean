import VerifiedTalmud.Catalog
/-! 6b:5. Before a transaction, changing a sale to a purchase affects the reported permission exactly for perishable goods. Combine the prospective sale restriction with the teaching supporting Reish Lakish on completed transactions. On the sale side completion changes the answer precisely for durable goods. -/
namespace Talmud.ZevidAndPerishableGoods
open Catalog

def words : List String := ["תניא", "כוותיה", "דר\"ל", "כשאמרו", "אסור", "לשאת", "ולתת", "עמהם", "לא", "אסרו", "אלא", "בדבר", "המתקיים", "אבל", "בדבר", "שאינו", "מתקיים", "לא", "ואפילו", "בדבר", "המתקיים", "נשא", "ונתן", "מותר", "תני", "רב", "זביד", "בדבי", "רבי", "אושעיא", "דבר", "שאין", "מתקיים", "מוכרין", "להם", "אבל", "אין", "לוקחין", "מהם"]

def initial (lasting buying : Bool) := !lasting && !buying
def afterSale (completed lasting buying : Bool) := completed || initial lasting buying

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 2).take 1 = ["דר\"ל"]) else
  if p = «rav-zevid» then decide ((words.drop 25).take 2 = ["רב", "זביד"]) else
  false

theorem textualCase (lasting : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 30).take 9 = ["דבר", "שאין", "מתקיים", "מוכרין", "להם", "אבל", "אין", "לוקחין", "מהם"]) ∧
    (initial lasting true ≠ initial lasting false ↔ lasting = false) := by
  refine ⟨by decide, ?_⟩
  cases lasting <;> decide

theorem consequence (lasting : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 18).take 6 = ["ואפילו", "בדבר", "המתקיים", "נשא", "ונתן", "מותר"]) ∧
    (afterSale true lasting false ≠ afterSale false lasting false ↔ lasting = true) := by
  refine ⟨by decide, ?_⟩
  cases lasting <;> decide

end Talmud.ZevidAndPerishableGoods

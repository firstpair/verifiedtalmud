import VerifiedTalmud.Catalog
/-! 43a:2–3. The flags record whether the bailee is a money changer and whether the money is bound. Only a money changer with unbound money may use it, and then he is liable for its loss; Rabbi Yehuda puts a storekeeper with the money changer. The flags record whether the money is tied and whether it is sealed. Rav Yehuda reads “bound” as tied and sealed, so money tied but unsealed may still be used. Rav Mari’s unusual knot is left unresolved and is not modeled. -/
namespace Talmud.BoundMoneyWithChanger
open Catalog

def paragraph2 : List String := ["מתני׳", "המפקיד", "מעות", "אצל", "שולחני", "אם", "צרורין", "לא", "ישתמש", "בהן", "לפיכך", "אם", "אבדו", "אינו", "חייב", "באחריותן", "מותרין", "ישתמש", "בהן", "לפיכך", "אם", "אבדו", "חייב", "באחריותן", "אצל", "בעל", "הבית", "בין", "צרורין", "ובין", "מותרין", "לא", "ישתמש", "בהן", "לפיכך", "אם", "אבדו", "אינו", "חייב", "באחריותן", "חנוני", "כבעל", "הבית", "דברי", "ר\"מ", "ר'", "יהודה", "אומר", "חנוני", "כשולחני:"]
def paragraph3 : List String := ["גמ׳", "משום", "דצרורין", "לא", "ישתמש", "בהן", "אמר", "רב", "אסי", "אמר", "רב", "יהודה", "בצרורין", "וחתומין", "שנו", "רב", "מרי", "אמר", "בקשר", "משונה", "איכא", "דאמרי", "בעי", "רב", "מרי", "קשר", "משונה", "מאי", "תיקו:"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayUse (changer bound : Bool) := changer && !bound
abbrev boundMeans (tied sealed : Bool) := tied && sealed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 45).take 3 = ["ר'", "יהודה", "אומר"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 60).take 2 = ["רב", "יהודה"]) else
  if p = «rav-mari-b-rachel» then decide ((words.drop 65).take 2 = ["רב", "מרי"]) else
  false

theorem textualCase (c b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 16).take 8 = ["מותרין", "ישתמש", "בהן", "לפיכך", "אם", "אבדו", "חייב", "באחריותן"]) ∧
    (mayUse c b = true ↔ c = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

theorem consequence (t s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 62).take 3 = ["בצרורין", "וחתומין", "שנו"]) ∧
    (mayUse true (boundMeans t s) = true ↔ (t = false ∨ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

end Talmud.BoundMoneyWithChanger

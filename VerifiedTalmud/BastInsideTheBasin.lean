import VerifiedTalmud.Catalog
/-! 58a:11. In the question of Rami bar Ḥama to Rav Ḥisda, take the fibrous lining to allow blood through but to stop the handful. With the lining present only the blood reaches the vessel. In this model of the reported distinction, permeability matters exactly when there is an intervening layer. The earlier reading about water alone need not yield the same result. -/
namespace Talmud.BastInsideTheBasin
open Catalog

def words : List String := ["איכא", "דאמרי", "הכי", "פשט", "ליה", "בדם", "כשר", "בקומץ", "פסול"]

def context58ap9 : List String := ["בעא", "מיניה", "רמי", "בר", "חמא", "מרב", "חסדא", "הניח", "סיב", "בתוך", "המזרק", "וקבל", "בו", "את", "הדם", "מהו", "מין", "בשאינו", "מינו", "חוצץ", "או", "אינו", "חוצץ", "כיון", "דמחלחל", "לא", "חייץ", "או", "דילמא", "לא", "שנא"]
def received (barrier permeates : Bool) := !barrier || permeates
def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((context58ap9.drop 2).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rav-chisda» then decide ((context58ap9.drop 5).take 2 = ["מרב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 5).take 4 = ["בדם", "כשר", "בקומץ", "פסול"]) ∧
    (((context58ap9.drop 23).take 4 = ["כיון", "דמחלחל", "לא", "חייץ"]) ∧ (received true true = true ∧ received true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (lining : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 0).take 5 = ["איכא", "דאמרי", "הכי", "פשט", "ליה"]) ∧
    (((context58ap9.drop 23).take 4 = ["כיון", "דמחלחל", "לא", "חייץ"]) ∧ (received lining true ≠ received lining false ↔ lining = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases lining <;> decide

end Talmud.BastInsideTheBasin

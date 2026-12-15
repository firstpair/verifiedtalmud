import VerifiedTalmud.Catalog
/-! 22a:1–2. The number counts the baraita’s items: one loaf, one pot insulated, a lamp and one kettle; some add a small fish. The first flag marks a prepared eiruv, the second that the act plainly serves Shabbat. Insulating food shows it is for Shabbat, so it is forbidden on the Festival whether or not an eiruv was set. -/
namespace Talmud.InsulatingWithoutAnEruv
open Catalog

def paragraph1 : List String := ["ומדליקין", "לו", "את", "הנר", "משום", "רבי", "יצחק", "אמרו", "אף", "צולין", "לו", "דג", "קטן", "תניא", "נמי", "הכי", "מי", "שלא", "הניח", "עירובי", "תבשילין", "אופין", "לו", "פת", "אחת", "וטומנין", "לו", "קדרה", "אחת", "ומדליקין", "לו", "את", "הנר", "ומחמין", "לו", "קיתון", "אחד", "ויש", "אומרים", "אף", "צולין", "לו", "דג", "קטן"]
def paragraph2 : List String := ["רבא", "אמר", "לעולם", "שהניח", "ושאני", "הטמנה", "דמוכחא", "מלתא", "דאדעתא", "דשבתא", "קעביד"]

def words : List String := paragraph1 ++ paragraph2
abbrev items (base : Nat) (withFish : Bool) : Nat := base + (if withFish then 1 else 0)
abbrev mayInsulate (preparedEiruv evidentForShabbat : Bool) : Bool := preparedEiruv && !evidentForShabbat

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 44).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 21).take 8 = ["אופין", "לו", "פת", "אחת", "וטומנין", "לו", "קדרה", "אחת"]) ∧
    (items 4 true = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 48).take 4 = ["ושאני", "הטמנה", "דמוכחא", "מלתא"]) ∧
    (mayInsulate e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.InsulatingWithoutAnEruv

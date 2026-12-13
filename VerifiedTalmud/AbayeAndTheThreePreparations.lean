import VerifiedTalmud.Catalog
/-! 22a:3. In Ḥananya’s report of Beit Shammai cited by Abaye, the three requirements coincide only for someone who plans all three activities and has prepared for each. Test the requirements jointly for that plan. Given adequate provisions for the planned baking and cooking, adding insulation to the plan changes the outcome exactly when no hot food was insulated in advance. This isolates the premise Abaye needs. -/
namespace Talmud.AbayeAndTheThreePreparations
open Catalog

def words : List String := ["איתיביה", "אביי", "חנניה", "אומר", "בית", "שמאי", "אומרים", "אין", "אופין", "אלא", "אם", "כן", "ערב", "בפת", "ואין", "מבשלין", "אלא", "א\"כ", "ערב", "בתבשיל", "ואין", "טומנין", "אלא", "אם", "כן", "היו", "לו", "חמין", "טמונין", "מערב", "יו\"ט", "הא", "היו", "לו", "חמין", "טמונין", "מיהא", "עביד", "ואע\"ג", "דמוכחא", "מלתא", "דאדעתא", "דשבת", "קעביד"]

def fits (bread dish hot bake cook cover : Bool) :=
  (!bake || bread) && (!cook || dish) && (!cover || hot)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (b d h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 7).take 7 = ["אין", "אופין", "אלא", "אם", "כן", "ערב", "בפת"] ∧
     (words.drop 14).take 6 = ["ואין", "מבשלין", "אלא", "א\"כ", "ערב", "בתבשיל"] ∧
     (words.drop 20).take 9 = ["ואין", "טומנין", "אלא", "אם", "כן", "היו", "לו", "חמין", "טמונין"]) ∧
    (fits b d h true true true = true ↔ b = true ∧ d = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> cases h <;> decide

theorem consequence (b d h x y : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 31).take 7 = ["הא", "היו", "לו", "חמין", "טמונין", "מיהא", "עביד"] ∧
     (words.drop 38).take 6 = ["ואע\"ג", "דמוכחא", "מלתא", "דאדעתא", "דשבת", "קעביד"]) ∧
    (fits b d h x y false = true → (fits b d h x y true = false ↔ h = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> cases h <;> cases x <;> cases y <;> decide

end Talmud.AbayeAndTheThreePreparations

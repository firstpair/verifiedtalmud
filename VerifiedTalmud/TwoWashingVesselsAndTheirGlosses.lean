import VerifiedTalmud.Catalog
/-! 77b:10. The aligned translation identifies Rav Yehuda in this sequence of wordplays. The larger vessel washes everything, the smaller washes the bride. These are offered as wordplays. Each two-word gloss identifies exactly one of the vessels in the pair. -/
namespace Talmud.TwoWashingVesselsAndTheirGlosses
open Catalog

def words : List String := ["כופתא", "כוף", "ותיב", "לבני", "לבני", "בני", "הוצא", "חציצה", "חצבא", "שחוצב", "מים", "מן", "הנהר", "כוזה", "כזה", "שוטיתא", "שטותא", "משיכלא", "מאשי", "כולה", "משכילתא", "משיא", "כלתא", "אסיתא", "חסירתא", "בוכנה", "בוא", "ואכנה"]

abbrev washing855 (small : Bool) : List String := if small then ["משיא", "כלתא"] else ["מאשי", "כולה"]

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 20).take 3 = ["משכילתא", "משיא", "כלתא"]) else
  false

theorem textualCase (small : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 17).take 6 = ["משיכלא", "מאשי", "כולה", "משכילתא", "משיא", "כלתא"]) ∧
    (washing855 small = ["משיא", "כלתא"] ↔ small = true) := by
  refine ⟨by decide, ?_⟩
  cases small <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 17).take 6 = ["משיכלא", "מאשי", "כולה", "משכילתא", "משיא", "כלתא"]) ∧
    (washing855 a = washing855 b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoWashingVesselsAndTheirGlosses

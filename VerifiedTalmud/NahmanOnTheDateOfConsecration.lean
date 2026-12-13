import VerifiedTalmud.Catalog
/-! 30b:27. On the chronology Rava transmits from Rav Naḥman, the Sages permit the offspring where the status subsequently changed. Rabbi Eliezer’s objection then distinguishes the views. A simultaneous event is counted on the consecrated side. For the Sages, moving consecration from an earlier date to a later one changes the verdict exactly when the act falls in the intervening interval. The endpoints differ because the first date starts the consecrated status. -/
namespace Talmud.NahmanOnTheDateOfConsecration
open Catalog

def words : List String := ["רבא", "אמר", "רב", "נחמן", "מחלוקת", "כשנרבעו", "כשהן", "חולין", "דרבי", "אליעזר", "סבר", "ביזוי", "מילתא", "ורבנן", "סברי", "הואיל", "ואשתנו", "מותרין", "אבל", "נרבעו", "כשהן", "מוקדשין", "דברי", "הכל", "אסורין"]

def allowed (eliezer : Bool) (act consecration : Nat) :=
  eliezer = false ∧ act < consecration

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["רב", "נחמן"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 2 = ["דרבי", "אליעזר"]) else
  false

theorem textualCase (t c : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 4 = ["מחלוקת", "כשנרבעו", "כשהן", "חולין"] ∧
     (words.drop 18).take 7 = ["אבל", "נרבעו", "כשהן", "מוקדשין", "דברי", "הכל", "אסורין"]) ∧
    ((allowed false t c ∧ ¬ allowed true t c) ↔ t < c) := by
  refine ⟨by decide, ?_⟩
  simp [allowed]

theorem consequence (a b t : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 13).take 5 = ["ורבנן", "סברי", "הואיל", "ואשתנו", "מותרין"]) ∧
    (a ≤ b → ((¬ allowed false t a ∧ allowed false t b) ↔ a ≤ t ∧ t < b)) := by
  refine ⟨by decide, ?_⟩
  simp [allowed] <;> omega

end Talmud.NahmanOnTheDateOfConsecration

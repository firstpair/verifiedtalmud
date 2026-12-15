import VerifiedTalmud.Catalog
/-! 25a:2–3. Produce in front of a vessel, or coins in front of a pouch, belong to the finder; if part is inside the vessel or pouch and part on the ground, he must proclaim. The flags mark contents inside and contents partly on the ground. Once the owner of the marked item has come and taken it, the finder acquires the unmarked item. The first flag marks that the owner took his marked item, the second that the item in question has a mark. -/
namespace Talmud.FoundProduceBeforeTheVessel
open Catalog

def paragraph2 : List String := ["גמ׳", "טעמא", "דמצא", "פירות", "בכלי", "ומעות", "בכיס", "הא", "כלי", "ולפניו", "פירות", "כיס", "ולפניו", "מעות", "הרי", "אלו", "שלו", "תנינא", "להא", "דתנו", "רבנן", "מצא", "כלי", "ולפניו", "פירות", "כיס", "ולפניו", "מעות", "הרי", "אלו", "שלו", "מקצתן", "בכלי", "ומקצתן", "על", "גבי", "קרקע", "מקצתן", "בכיס", "ומקצתן", "על", "גבי", "קרקע", "חייב", "להכריז"]
def paragraph3 : List String := ["ורמינהו", "מצא", "דבר", "שאין", "בו", "סימן", "בצד", "דבר", "שיש", "בו", "סימן", "חייב", "להכריז", "בא", "בעל", "סימן", "ונטל", "את", "שלו", "זכה", "הלה", "בדבר", "שאין", "בו", "סימן"]

def words : List String := paragraph2 ++ paragraph3
abbrev mustProclaim (inside partlyOnGround : Bool) : Bool := inside || partlyOnGround
abbrev finderKeeps (ownerTookMarked itemHasMark : Bool) : Bool := ownerTookMarked && !itemHasMark

theorem textualCase (p : Bool) :
    ((words.drop 21).take 10 = ["מצא", "כלי", "ולפניו", "פירות", "כיס", "ולפניו", "מעות", "הרי", "אלו", "שלו"]) ∧
    (mustProclaim false false = false ∧ mustProclaim true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (m : Bool) :
    ((words.drop 58).take 12 = ["בא", "בעל", "סימן", "ונטל", "את", "שלו", "זכה", "הלה", "בדבר", "שאין", "בו", "סימן"]) ∧
    (finderKeeps true m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.FoundProduceBeforeTheVessel

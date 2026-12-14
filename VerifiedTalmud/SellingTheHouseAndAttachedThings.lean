import VerifiedTalmud.Catalog
/-! 65b:4–5. The flags mark a fixture of the house, an item attached to the ground, and Rabbi Eliezer’s view. The door, bar and lock are included; a fixed mortar is not. The same flags. Rabbi Eliezer says whatever is attached to the ground is like the ground; when the seller says “it and all it contains” everything is sold, though not the cistern or cellar. -/
namespace Talmud.SellingTheHouseAndAttachedThings
open Catalog

def paragraph4 : List String := ["תנו", "רבנן", "המוכר", "את", "הבית", "מכר", "את", "הדלת", "ואת", "הנגר", "ואת", "המנעול", "אבל", "לא", "את", "המפתח", "מכר", "את", "המכתשת", "החקוקה", "אבל", "לא", "את", "הקבועה", "מכר", "האיצטרוביל", "אבל", "לא", "את", "הקלת", "לא", "את", "התנור", "ולא", "את", "הכירים", "ולא", "את", "הריחים", "ר'", "אליעזר", "אומר", "כל", "המחובר", "לקרקע", "הרי", "הוא", "כקרקע"]
def paragraph5 : List String := ["בזמן", "שאמר", "לו", "הוא", "וכל", "מה", "שבתוכו", "הרי", "כולן", "מכורין", "בין", "כך", "ובין", "כך", "לא", "מכר", "לא", "את", "הבור", "ולא", "את", "הדות", "ולא", "את", "היציע"]

def words : List String := paragraph4 ++ paragraph5
abbrev included (fixed attached eliezerView : Bool) := fixed || (attached && eliezerView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 40).take 4 = ["אליעזר", "אומר", "כל", "המחובר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 7 = ["מכר", "את", "הדלת", "ואת", "הנגר", "ואת", "המנעול"]) ∧
    (included true e e = true ∧ included false true false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 51).take 7 = ["הוא", "וכל", "מה", "שבתוכו", "הרי", "כולן", "מכורין"]) ∧
    (included false true true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.SellingTheHouseAndAttachedThings

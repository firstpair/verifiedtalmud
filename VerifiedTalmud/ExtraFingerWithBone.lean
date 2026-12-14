import VerifiedTalmud.Catalog
/-! 45a:8. The first flag records a bone in the digit. The second records the condition added by Rabbi Yoḥanan that it was counted in line with the others on the hand. Both the bone and the alignment are needed in this reading. -/
namespace Talmud.ExtraFingerWithBone
open Catalog

def words : List String := ["היתה", "בו", "יתרת", "וחתכה", "אם", "יש", "בה", "עצם", "פסול", "ואם", "לאו", "כשר:", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "ר'", "יוחנן", "והוא", "שנספרת", "ע\"ג", "היד"]

abbrev unfit (bone aligned : Bool) := bone && aligned

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 13).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 1 = ["יוחנן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 8 = ["אם", "יש", "בה", "עצם", "פסול", "ואם", "לאו", "כשר:"]) ∧
    (unfit false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (b c : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 2 = ["והוא", "שנספרת"]) ∧
    (unfit b c = true ↔ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

end Talmud.ExtraFingerWithBone

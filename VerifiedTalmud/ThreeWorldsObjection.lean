import VerifiedTalmud.Catalog
/-! 90b:18. Rabbi Yishmael’s question assumes this world and the world to come only. Count the two expressions of the doubled verb and the further verse he cites. -/
namespace Talmud.ThreeWorldsObjection
open Catalog

def words : List String := ["כתנאי", "הכרת", "תכרת", "הכרת", "בעולם", "הזה", "תכרת", "לעולם", "הבא", "דברי", "ר\"ע", "אמר", "לו", "ר'", "ישמעאל", "והלא", "כבר", "נאמר", "(במדבר", "טו,", "ל)", "את", "ה'", "הוא", "מגדף", "ונכרתה", "וכי", "שלשה", "עולמים", "יש", "אלא", "ונכרתה", "בעולם", "הזה", "הכרת", "לעולם", "הבא", "הכרת", "תכרת", "דברה", "תורה", "כלשון", "בני", "אדם"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 14).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 26).take 4 = ["וכי", "שלשה", "עולמים", "יש"]) ∧
    (w = 2 → ¬ 3 ≤ w) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 3).take 6 = ["הכרת", "בעולם", "הזה", "תכרת", "לעולם", "הבא"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeWorldsObjection

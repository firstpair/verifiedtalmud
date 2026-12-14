import VerifiedTalmud.Catalog
/-! 21b:4. Code the two signs as true and false and compare any two answers. The flags record being a shepherd and being a sage. -/
namespace Talmud.FetalDischargeSign
open Catalog

def words : List String := ["היכי", "דמי", "טינוף", "אמר", "רבא", "כדאמרי", "רעותא", "דצלתא", "אצר", "חיותא", "ושמואל", "אמר", "בעבועי", "דדמא", "וצריך", "להראותו", "לחכם", "חכם", "מנא", "ידע", "אמר", "רב", "פפא", "רועה", "חכם"]

abbrev canJudge (shepherd sage : Bool) := shepherd && sage

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 1 = ["רבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 1 = ["ושמואל"]) else
  if p = «rav-pappa» then decide ((words.drop 21).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 6).take 4 = ["רעותא", "דצלתא", "אצר", "חיותא"] ∧
     (words.drop 12).take 2 = ["בעבועי", "דדמא"]) ∧
    ((a == b) = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (s w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 14).take 3 = ["וצריך", "להראותו", "לחכם"] ∧
     (words.drop 23).take 2 = ["רועה", "חכם"]) ∧
    (canJudge s w = true ↔ s = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

end Talmud.FetalDischargeSign

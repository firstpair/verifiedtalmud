import VerifiedTalmud.Catalog
/-! 78b:11–12. Give each gloss one flag. The local explanation and Rava’s are reported side by side. The flag records the answer naming silver. The two versions agree on this dependence and differ on what he said. -/
namespace Talmud.SilverOrGoldSaddle
open Catalog

def paragraph11 : List String := ["השוכר", "את", "החמור", "והבריקה", "מאי", "והבריקה", "הכא", "תרגימו", "נהוריתא", "רבא", "אמר", "אבזקת"]
def paragraph12 : List String := ["ההוא", "דאמר", "להו", "אבזקת", "במילתא", "דמלכא", "אמרו", "ליה", "במאי", "בטלי", "כסף", "או", "בטלי", "דהב", "איכא", "דאמרי", "בטלי", "כסף", "אמר", "וקטלוה", "איכא", "דאמרי", "בטלי", "דהב", "אמר", "ושבקוה"]

def words : List String := paragraph11 ++ paragraph12
abbrev differ (a b : Bool) := a != b
abbrev killed (silver : Bool) := silver

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 9).take 3 = ["רבא", "אמר", "אבזקת"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 6 = ["הכא", "תרגימו", "נהוריתא", "רבא", "אמר", "אבזקת"]) ∧
    (differ a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 28).take 4 = ["בטלי", "כסף", "אמר", "וקטלוה"] ∧
     (words.drop 34).take 4 = ["בטלי", "דהב", "אמר", "ושבקוה"]) ∧
    (killed s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SilverOrGoldSaddle

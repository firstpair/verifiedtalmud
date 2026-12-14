import VerifiedTalmud.Catalog
/-! 86a:5–6. The first flag marks bones that separated and the second that they fell downward; those that rose upward were drawn toward burning. The first flag marks bones that separated and the second that this happened after the sprinkling of blood. Bones that separated before it are permitted by the sprinkling. -/
namespace Talmud.BonesThatSeparatedFromTheAltar
open Catalog

def paragraph5 : List String := ["פירשו", "לא", "יעלו", "[וכו']:", "אמר", "רבי", "זירא", "לא", "שנו", "אלא", "שפירשו", "כלפי", "מטה", "אבל", "כלפי", "מעלה", "קרובי", "הוא", "דאקריבו", "לעיכול", "ואפילו", "פירשו"]
def paragraph6 : List String := ["אמר", "רבה", "הכי", "קאמר", "לא", "שנו", "אלא", "שפירשו", "לאחר", "זריקה", "אבל", "פירשו", "קודם", "זריקה", "אתאי", "זריקה", "ושריתינהו", "אפי'", "למעבד", "מינייהו", "קתא", "דסכיני"]

def words : List String := paragraph5 ++ paragraph6
abbrev descendsZeira (separated downward : Bool) := separated && downward
abbrev descendsRabbah (separated afterSprinkling : Bool) := separated && afterSprinkling

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 5).take 2 = ["רבי", "זירא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 22).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase (s d : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 7).take 9 = ["לא", "שנו", "אלא", "שפירשו", "כלפי", "מטה", "אבל", "כלפי", "מעלה"]) ∧
    (descendsZeira s d = true ↔ s = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence (s a : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 26).take 10 = ["לא", "שנו", "אלא", "שפירשו", "לאחר", "זריקה", "אבל", "פירשו", "קודם", "זריקה"]) ∧
    (descendsRabbah s a = true ↔ s = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

end Talmud.BonesThatSeparatedFromTheAltar

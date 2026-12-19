import VerifiedTalmud.Catalog
/-! 13a:1. Rav Dimi reports Reish Lakish in the name of Rabbi Shimon bar Abba. In the direction of plowing take the middle field in full, plus a single furrow into each neighbor. Assume enough room in each. With a furrow of one hundred cubits the overall span exceeds the central extent by two hundred cubits. Recover the central extent from any such span. -/
namespace Talmud.LengthOfTheTwoFurrows
open Catalog

def words : List String := ["שלש", "שדות", "ושתי", "מענות", "וכמה", "מלא", "מענה", "מאה", "אמה", "כדתניא", "החורש", "את", "הקבר", "עושה", "בית", "הפרס", "מלא", "מענה", "מאה", "אמה"]

def context12bp13 : List String := ["ורבנן", "עד", "כמה", "כי", "אתא", "רב", "דימי", "אמר", "ר\"ל", "אמר", "ר\"ש", "בר", "אבא"]
def spanLength (middle furrow : Nat) := furrow + middle + furrow
def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((context12bp13.drop 5).take 2 = ["רב", "דימי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context12bp13.drop 8).take 1 = ["ר\"ל"]) else
  if p = «rabbi-shimon-b-abba» then decide ((context12bp13.drop 10).take 3 = ["ר\"ש", "בר", "אבא"]) else
  false

theorem textualCase (m f : Nat) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-shimon-b-abba» = true ∧
     (words.drop 0).take 4 = ["שלש", "שדות", "ושתי", "מענות"]) ∧
    (spanLength m f - m = 2 * f) := by
  refine ⟨by decide, ?_⟩
  unfold spanLength; omega

theorem consequence (m s : Nat) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-shimon-b-abba» = true ∧
     (words.drop 4).take 5 = ["וכמה", "מלא", "מענה", "מאה", "אמה"] ∧
     (words.drop 10).take 10 = ["החורש", "את", "הקבר", "עושה", "בית", "הפרס", "מלא", "מענה", "מאה", "אמה"]) ∧
    (spanLength m 100 = s ↔ m + 200 = s) := by
  refine ⟨by decide, ?_⟩
  unfold spanLength; omega

end Talmud.LengthOfTheTwoFurrows

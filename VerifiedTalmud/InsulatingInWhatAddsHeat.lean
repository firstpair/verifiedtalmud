import VerifiedTalmud.Catalog
/-! 39a:8. At 39b:1 the Sages forbade insulating in what adds heat, even before Shabbat. The flag says whether the insulation adds heat. No; Ulla’s dissent and Rav Naḥman’s reply concern the Tiberias pipe. -/
namespace Talmud.InsulatingInWhatAddsHeat
open Catalog

def words : List String := ["אמר", "רב", "חסדא"]

def context39ap8 : List String := ["אמר", "רב", "חסדא"]
def context39bp1 : List String := ["ממעשה", "שעשו", "אנשי", "טבריא", "ואסרי", "להו", "רבנן", "בטלה", "הטמנה", "בדבר", "המוסיף", "הבל", "ואפילו", "מבעוד", "יום", "אמר", "עולא", "הלכה", "כאנשי", "טבריא", "א\"ל", "רב", "נחמן", "כבר", "תברינהו", "אנשי", "טבריא", "לסילונייהו:"]
abbrev allowed2421 (addsHeat : Bool) : Bool := !addsHeat
def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context39ap8.drop 0).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context39bp1.drop 20).take 3 = ["א\"ל", "רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "חסדא"]) ∧
    (allowed2421 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 1).take 2 = ["רב", "חסדא"]) ∧
    (allowed2421 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InsulatingInWhatAddsHeat

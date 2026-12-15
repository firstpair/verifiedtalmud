import VerifiedTalmud.Catalog
/-! 39b:1–2. The flags mark following the people of Tiberias and that they themselves retracted. Ulla rules like them; Rav Naḥman (taken as Rav Naḥman bar Yaakov) answers that they already broke their pipes. The flags mark water heated on Shabbat and washing the whole body. The baraita allows face, hands and feet with water heated on Shabbat eve, but not the whole body. -/
namespace Talmud.TiberiasPipesAndWashingWater
open Catalog

def paragraph1 : List String := ["ממעשה", "שעשו", "אנשי", "טבריא", "ואסרי", "להו", "רבנן", "בטלה", "הטמנה", "בדבר", "המוסיף", "הבל", "ואפילו", "מבעוד", "יום", "אמר", "עולא", "הלכה", "כאנשי", "טבריא", "א\"ל", "רב", "נחמן", "כבר", "תברינהו", "אנשי", "טבריא", "לסילונייהו:"]
def paragraph2 : List String := ["מעשה", "שעשו", "אנשי", "טבריא:", "מאי", "רחיצה", "אילימא", "רחיצת", "כל", "גופו", "אלא", "חמין", "שהוחמו", "בשבת", "הוא", "דאסורין", "הא", "חמין", "שהוחמו", "מע\"ש", "מותרין", "והתניא", "חמין", "שהוחמו", "מע\"ש", "למחר", "רוחץ", "בהן", "פניו", "ידיו", "ורגליו", "אבל", "לא", "כל", "גופו", "אלא", "פניו", "ידיו", "ורגליו"]

def words : List String := paragraph1 ++ paragraph2
abbrev usePipeWater (followTiberias tiberiasRetracted : Bool) : Bool := followTiberias && !tiberiasRetracted
abbrev mayWash (heatedOnShabbat wholeBody : Bool) : Bool := !heatedOnShabbat && !wholeBody

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 16).take 1 = ["עולא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 21).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 23).take 4 = ["כבר", "תברינהו", "אנשי", "טבריא"]) ∧
    (usePipeWater true false = true ∧ usePipeWater f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (h b : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 54).take 9 = ["רוחץ", "בהן", "פניו", "ידיו", "ורגליו", "אבל", "לא", "כל", "גופו"]) ∧
    (mayWash false false = true ∧ mayWash h true = false ∧ mayWash true b = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases b <;> decide

end Talmud.TiberiasPipesAndWashingWater

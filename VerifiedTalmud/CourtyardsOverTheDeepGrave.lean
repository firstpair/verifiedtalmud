import VerifiedTalmud.Catalog
/-! 21a:2–3. The first flag marks a hollow beneath, the second doors carried on oxen. The hollow interposes against an unknown grave in the deep; the Gemara asks how Rabbi Yehuda (bar Il’ai), who holds that a tent not made by man is no tent, accounts for this. The first flag marks Rabbi Yose’s view (Rabbi Yose ben Ḥalafta), the second arrival at the Siloam. On the first view they went down into the water; Rabbi Yose says each lowered his cup and filled it from his place. -/
namespace Talmud.CourtyardsOverTheDeepGrave
open Catalog

def paragraph2 : List String := ["וסבר", "ר'", "יהודה", "כל", "אהל", "שאינו", "עשוי", "בידי", "אדם", "אינו", "אהל", "ורמינהו", "חצירות", "היו", "בנויות", "בירושלים", "ע\"ג", "הסלע", "ותחתיהם", "חלל", "מפני", "קבר", "התהום", "ומביאין", "נשים", "עוברות", "ויולדות", "שם", "ומגדלות", "בניהם", "שם", "לפרה"]
def paragraph3 : List String := ["ומביאין", "שוורים", "ועל", "גביהן", "דלתות", "ותינוקות", "יושבין", "על", "גביהן", "וכוסות", "של", "אבן", "בידיהם", "הגיעו", "לשילוח", "ירדו", "לתוך", "המים", "ומילאום", "ועלו", "וישבו", "להם", "רבי", "יוסי", "אומר", "ממקומו", "היה", "משלשל", "וממלא", "מפני", "קבר", "התהום"]

def words : List String := paragraph2 ++ paragraph3
abbrev shielded (hollowBeneath doorsOnOxen : Bool) : Bool := hollowBeneath || doorsOnOxen
abbrev descendsToWater (yoseView atSiloam : Bool) : Bool := atSiloam && !yoseView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["ר'", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 54).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 18).take 5 = ["ותחתיהם", "חלל", "מפני", "קבר", "התהום"]) ∧
    (shielded true d = true ∧ shielded false false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 54).take 7 = ["רבי", "יוסי", "אומר", "ממקומו", "היה", "משלשל", "וממלא"]) ∧
    (descendsToWater false true = true ∧ descendsToWater true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CourtyardsOverTheDeepGrave

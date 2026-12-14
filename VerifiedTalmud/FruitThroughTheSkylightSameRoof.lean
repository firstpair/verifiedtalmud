import VerifiedTalmud.Catalog
/-! 36a:3–4. The first flag marks a move within the same roof, the second roofs of equal height. Rav Naḥman limits the mishna to one roof, and the baraita forbids moving from roof to roof even when the roofs are level. The first flag marks a day treated lightly (a Festival, not Shabbat), the second a move within one roof. On this side of the unresolved question the prohibition rests on the fear of belittling the lenient day, so it would not apply on Shabbat. -/
namespace Talmud.FruitThroughTheSkylightSameRoof
open Catalog

def paragraph3 : List String := ["והכא", "תנן", "משילין", "פירות", "דרך", "ארובה", "ביו'ט", "ואמר", "רב", "נחמן", "לא", "שנו", "אלא", "באותו", "הגג", "אבל", "מגג", "לגג", "לא", "ותניא", "נמי", "הכי", "אין", "מטלטלין", "מגג", "לגג", "אפי'", "כשגגותיהן", "שוין"]
def paragraph4 : List String := ["התם", "מאי", "(כל", "שכן", "שבת", "דחמירא", "או", "דלמא)", "הכא", "הוא", "דאסור", "משום", "יום", "טוב", "דקיל", "ואתי", "לזלזולי", "ביה", "אבל", "שבת", "דחמירא", "ולא", "אתי", "לזלזולי", "בה", "שפיר", "דמי"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayLower (sameRoof _levelRoofs : Bool) := sameRoof
abbrev forbiddenByDisrespect (lenientDay sameRoof : Bool) := lenientDay && !sameRoof

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 7).take 3 = ["ואמר", "רב", "נחמן"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 10).take 9 = ["לא", "שנו", "אלא", "באותו", "הגג", "אבל", "מגג", "לגג", "לא"]) ∧
    (mayLower false true = false ∧ mayLower false false = false ∧ mayLower true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 43).take 4 = ["דקיל", "ואתי", "לזלזולי", "ביה"]) ∧
    (forbiddenByDisrespect true false = true ∧ forbiddenByDisrespect false false = false ∧ forbiddenByDisrespect d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FruitThroughTheSkylightSameRoof

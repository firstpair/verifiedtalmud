import VerifiedTalmud.Catalog
import VerifiedTalmud.LotAndShechemEcho
/-! 10b:11. After the references to Lot and Samson, Horayot and Nazir share thirty-eight consecutive words, including the identification of Shechem son of Hamor. The final word differs in spelling. In the common passage the second and third cues are the plain, echoed in the phrase for a loaf, and the watered land. The order agrees with the earlier proof in Nazir. -/
namespace Talmud.HorayotLotAndShechem
open Catalog

def words : List String := ["(בראשית", "יג,", "י)", "וישא", "לוט", "(בראשית", "לט,", "ז)", "ותשא", "אשת", "אדניו", "את", "עיניה", "את", "עיניו", "(בראשית", "לד,", "ד)", "ויאמר", "שמשון", "[וגו']", "אותה", "קח", "לי", "כי", "היא", "ישרה", "בעיני", "וירא", "(בראשית", "לד,", "ב)", "וירא", "אותה", "שכם", "בן", "חמור", "את", "כל", "ככר", "הירדן", "(משלי", "ו,", "כו)", "כי", "בעד", "אשה", "זונה", "עד", "ככר", "לחם", "כי", "כלה", "משקה", "(הושע", "ב,", "ז)", "אלכה", "אחרי", "מאהבי", "נותני", "לחמי", "ומימי", "צמרי", "ופשתי", "שמני", "ושקויי"]

def shared := (words.drop 28).take 38
def earlier := LotAndShechemEcho.words.take 38

def inPassage (p : Person) : Bool :=
  if p = «lot» then decide ((words.drop 4).take 1 = ["לוט"]) else
  if p = «shechem» then decide ((words.drop 34).take 1 = ["שכם"]) else
  if p = «hamor» then decide ((words.drop 36).take 1 = ["חמור"]) else
  if p = «samson» then decide ((words.drop 19).take 1 = ["שמשון"]) else
  false

theorem textualCase  :
    (inPassage «lot» = true ∧
     inPassage «shechem» = true ∧
     inPassage «hamor» = true ∧
     inPassage «samson» = true ∧
     (words.drop 3).take 2 = ["וישא", "לוט"] ∧
     (words.drop 18).take 2 = ["ויאמר", "שמשון"] ∧
     (words.drop 32).take 5 = ["וירא", "אותה", "שכם", "בן", "חמור"]) ∧
    (shared = earlier ∧ shared.length = 38 ∧ words[66]? ≠ LotAndShechemEcho.words[38]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «lot» = true ∧
     inPassage «shechem» = true ∧
     inPassage «hamor» = true ∧
     inPassage «samson» = true ∧
     (words.drop 37).take 4 = ["את", "כל", "ככר", "הירדן"] ∧
     (words.drop 48).take 6 = ["עד", "ככר", "לחם", "כי", "כלה", "משקה"]) ∧
    (shared = earlier ∧ LotAndShechemEcho.echoes.drop 1 = [shared[11]?.getD "", shared[25]?.getD ""] ∧ shared[11]? = shared[21]?) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, LotAndShechemEcho.consequence.2.1, by decide⟩

end Talmud.HorayotLotAndShechem

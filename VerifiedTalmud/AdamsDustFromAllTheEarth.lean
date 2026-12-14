import VerifiedTalmud.Catalog
/-! 38a:18. The first flag follows Rabbi Meir; the second records the verse that the Lord’s eyes roam over all the earth, which he joins to “Your eyes saw my unshaped flesh”. Rav Oshaya, who goes on in Rav’s name, is not linked: his catalog entry is uncertain. The eyes that saw the unformed body roam over the whole earth, so the body came from the whole earth. -/
namespace Talmud.AdamsDustFromAllTheEarth
open Catalog

def words : List String := ["תניא", "היה", "ר'", "מאיר", "אומר", "אדם", "הראשון", "מכל", "העולם", "כולו", "הוצבר", "עפרו", "שנאמר", "(תהלים", "קלט,", "טז)", "גלמי", "ראו", "עיניך", "(וכתיב", "(דברי", "הימים", "ב", "טז,", "ט)", "כי", "ה'", "עיניו", "משוטטות", "בכל", "הארץ)", "אמר", "רב", "אושעיא", "משמיה", "דרב", "אדם", "הראשון"]

abbrev fromAllLands (meirView eyesRoamAllEarth : Bool) := meirView && eyesRoamAllEarth

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 3 = ["מאיר", "אומר", "אדם"]) else
  if p = «adam» then decide ((words.drop 5).take 3 = ["אדם", "הראשון", "מכל"]) else
  if p = «rav» then decide ((words.drop 34).take 3 = ["משמיה", "דרב", "אדם"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «adam» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 5 = ["מכל", "העולם", "כולו", "הוצבר", "עפרו"]) ∧
    (fromAllLands true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «adam» = true ∧
     inPassage «rav» = true ∧
     (words.drop 27).take 3 = ["עיניו", "משוטטות", "בכל"]) ∧
    (fromAllLands true true = true ∧ fromAllLands false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AdamsDustFromAllTheEarth

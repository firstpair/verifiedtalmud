import VerifiedTalmud.Catalog
/-! 26a:16. The party is named in 26a:8. Rabbi Ḥiyya bar Zarnokei and Rabbi Shimon ben Yehotzadak are already on the roof. Assume no other way up. For Reish Lakish, still below, access depends on the ladder. Removing it leaves access only for those already above. -/
namespace Talmud.RoofLadderAtAsya
open Catalog

def words : List String := ["אמרו", "טרודא", "הוא", "דין", "כי", "מטו", "להתם", "סליקו", "לאיגרא", "שלפוה", "לדרגא", "מתותיה"]

def context26ap8 : List String := ["ר'", "חייא", "בר", "זרנוקי", "ור\"ש", "בן", "יהוצדק", "הוו", "קאזלי", "לעבר", "שנה", "בעסיא", "פגע", "בהו", "ריש", "לקיש", "איטפיל", "בהדייהו", "אמר", "איזיל", "איחזי", "היכי", "עבדי", "עובדא"]
def canJoin (alreadyAbove ladderPresent : Bool) := alreadyAbove || ladderPresent
def inPassage (p : Person) : Bool :=
  if p = «rabbi-hiyya-b-zarnokei» then decide ((context26ap8.drop 0).take 4 = ["ר'", "חייא", "בר", "זרנוקי"]) else
  if p = «rabbi-shimon-b-yehotsadak» then decide ((context26ap8.drop 4).take 3 = ["ור\"ש", "בן", "יהוצדק"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context26ap8.drop 14).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hiyya-b-zarnokei» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 7).take 2 = ["סליקו", "לאיגרא"]) ∧
    (canJoin true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (above : Bool) :
    (inPassage «rabbi-hiyya-b-zarnokei» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 9).take 3 = ["שלפוה", "לדרגא", "מתותיה"]) ∧
    (canJoin above false = true ↔ above = true) := by
  refine ⟨by decide, ?_⟩
  cases above <;> decide

end Talmud.RoofLadderAtAsya

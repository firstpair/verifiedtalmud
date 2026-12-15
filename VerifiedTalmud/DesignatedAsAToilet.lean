import VerifiedTalmud.Catalog
/-! 10a:13. The first flag marks a building already used, the second that designation alone counts. Rav Adda spoke of a new bathhouse not yet used; it bars prayer only if designation counts. Rav Adda is not named, since the text does not settle which Rav Adda he is. The flags are as before. Ravina asks whether designating a place as a toilet counts; if it does, prayer there is barred even before use. The dilemma was not resolved. -/
namespace Talmud.DesignatedAsAToilet
open Catalog

def words : List String := ["אלא", "כי", "קאמר", "רב", "אדא", "בחדתי", "והא", "מבעיא", "בעא", "ליה", "רבינא", "הזמינו", "לבית", "הכסא", "מהו", "יש", "זימון", "או", "אין", "זימון", "ולא", "איפשיטא", "ליה", "לאו", "הוא", "הדין", "למרחץ", "לא", "דילמא"]

abbrev prayerBarred (used designatedCounts : Bool) : Bool := used || designatedCounts

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 8).take 3 = ["בעא", "ליה", "רבינא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 3).take 3 = ["רב", "אדא", "בחדתי"]) ∧
    (prayerBarred false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (u : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 11).take 9 = ["הזמינו", "לבית", "הכסא", "מהו", "יש", "זימון", "או", "אין", "זימון"]) ∧
    (prayerBarred u true = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.DesignatedAsAToilet

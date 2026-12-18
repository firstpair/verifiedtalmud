import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 36b:4–6. Yirmeya bar Abba corrects the report transmitted through Giddul to Rav Yehuda. Even where a young animal has grown, the recognition concern does not disqualify its Israelite donor. Giddul has no patronymic here. Compare the reach of the reports about a blemish already present at transfer. Sura transmits the donor case. Pumbedita transmits the version extending trust even to the priest, accepted in the conclusion. A narrower report alone gives no rejection. -/
namespace Talmud.GiddulAndTheTwoSchools
open Catalog

def paragraph4 : List String := ["אמר", "ר'", "ירמיה", "בר", "אבא", "מנא", "ליה", "ליהודה", "הא", "אנא", "בגידול", "קבעתיה", "וגידול", "קבע", "בדידיה", "והכי", "א\"ל", "נאמן", "ישראל", "לומר", "בכור", "זה", "נתתי", "לכהן", "במומו"]
def paragraph5 : List String := ["ישראל", "פשיטא", "לא", "צריך", "בקטן", "והגדיל", "מהו", "דתימא", "לא", "קים", "ליה", "קמ\"ל"]
def paragraph6 : List String := ["בסורא", "מתנו", "כלשנא", "בתרא", "בפומבדיתא", "כלשנא", "קמא", "והלכתא", "אפילו", "כלשנא", "קמא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev trusted1457 (first priest : Bool) := !priest || first
abbrev growthConcern1457 (young grew : Bool) := young && grew

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 1).take 4 = ["ר'", "ירמיה", "בר", "אבא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 7).take 1 = ["ליהודה"]) else
  if p = «giddul-bekhorot-36b» then decide ((words.drop 10).take 1 = ["בגידול"]) else
  false

theorem textualCase (y g : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «giddul-bekhorot-36b» = true ∧
     (words.drop 17).take 8 = ["נאמן", "ישראל", "לומר", "בכור", "זה", "נתתי", "לכהן", "במומו"] ∧
     (words.drop 29).take 8 = ["בקטן", "והגדיל", "מהו", "דתימא", "לא", "קים", "ליה", "קמ\"ל"]) ∧
    ((growthConcern1457 y g = true ∧ trusted1457 false false = true) ↔ y = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases g <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «giddul-bekhorot-36b» = true ∧
     (words.drop 37).take 11 = ["בסורא", "מתנו", "כלשנא", "בתרא", "בפומבדיתא", "כלשנא", "קמא", "והלכתא", "אפילו", "כלשנא", "קמא"]) ∧
    (trusted1457 true p ≠ trusted1457 false p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.GiddulAndTheTwoSchools

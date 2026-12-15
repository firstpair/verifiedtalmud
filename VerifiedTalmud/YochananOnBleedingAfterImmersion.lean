import VerifiedTalmud.Catalog
/-! 66a:13–15. Rabbi Yoḥanan suggests the gossip of her town has affected her and tells her to have relations with her husband by the river. The flag marks bleeding after immersion. Rav Yosef reports a case in Pumbedita where the woman followed this advice and was cured. -/
namespace Talmud.YochananOnBleedingAfterImmersion
open Catalog

def paragraph13 : List String := ["ההיא", "דאתאי", "לקמיה", "דרבי", "יוחנן", "דכל", "אימת", "דהות", "סלקא", "מטבילת", "מצוה", "הות", "קחזיא", "דמא", "א\"ל", "שמא", "דימת", "עיריך", "עלתה", "ביך", "לכי", "והבעלי", "לו", "ע\"ג", "הנהר"]
def paragraph14 : List String := ["איכא", "דאמר", "אמר", "לה", "תגלי", "לחברותיך", "כי", "היכי", "דתהוו", "עליך", "להך", "גיסא", "נתהוו", "עלך", "להך", "גיסא", "ואיכא", "דאמר", "אמר", "לה", "גלי", "לחברותיך", "כי", "היכי", "דלבעו", "עליך", "רחמים", "דתניא", "(ויקרא", "יג,", "מה)", "וטמא", "טמא", "יקרא", "צריך", "להודיע", "צערו", "לרבים", "ורבים", "מבקשים", "עליו", "רחמים"]
def paragraph15 : List String := ["אמר", "רב", "יוסף", "הוה", "עובדא", "בפומבדיתא", "ואתסי"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev gossipCause (p : Person) (bleedsAfterImmersion : Bool) : Bool := decide (p = «rabbi-yochanan-b-napacha») && bleedsAfterImmersion
abbrev curedLikewise (p : Person) (place : String) : Bool := decide (p = «rav-yosef-b-chiyya») && place == "Pumbedita"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["דרבי", "יוחנן"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 67).take 3 = ["אמר", "רב", "יוסף"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 15).take 10 = ["שמא", "דימת", "עיריך", "עלתה", "ביך", "לכי", "והבעלי", "לו", "ע\"ג", "הנהר"]) ∧
    (gossipCause «rabbi-yochanan-b-napacha» b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 70).take 4 = ["הוה", "עובדא", "בפומבדיתא", "ואתסי"]) ∧
    (curedLikewise «rav-yosef-b-chiyya» "Pumbedita" = true ∧ curedLikewise «rav-yosef-b-chiyya» "Sura" = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YochananOnBleedingAfterImmersion

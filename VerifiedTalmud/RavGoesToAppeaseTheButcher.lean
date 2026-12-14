import VerifiedTalmud.Catalog
/-! 87a:16. The flags mark that Rav was wronged and that the offender came to apologize. The butcher did not come, so Rav went himself. Rav Huna foresaw that Rav was going to kill a person, for the butcher would rebuff him; the model only records that one who was not wronged has no reason to go. -/
namespace Talmud.RavGoesToAppeaseTheButcher
open Catalog

def words : List String := ["רב", "הוה", "ליה", "מילתא", "בהדי", "ההוא", "טבחא", "לא", "אתא", "לקמיה", "במעלי", "יומא", "דכפורי", "אמר", "איהו", "איזיל", "אנא", "'", "לפיוסי", "ליה", "פגע", "ביה", "רב", "הונא", "אמר", "ליה", "להיכא", "קא", "אזיל", "מר", "אמר", "ליה", "לפיוסי", "לפלניא", "אמר", "אזיל", "אבא", "למיקטל", "נפשא", "אזל", "וקם", "עילויה", "הוה", "יתיב", "וקא", "פלי", "רישא", "דלי", "עיניה", "וחזייה", "אמר", "ליה", "אבא", "את", "זיל", "לית", "לי", "מילתא", "בהדך", "בהדי", "דקא", "פלי", "רישא", "אישתמיט", "גרמא", "ומחייה", "בקועיה", "וקטליה"]

abbrev goesToAppease (wronged offenderCame : Bool) : Bool := wronged && !offenderCame

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["רב", "הוה", "ליה"]) else
  if p = «rav-huna» then decide ((words.drop 20).take 4 = ["פגע", "ביה", "רב", "הונא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 7).take 6 = ["לא", "אתא", "לקמיה", "במעלי", "יומא", "דכפורי"]) ∧
    (goesToAppease true false = true ∧ goesToAppease w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 34).take 5 = ["אמר", "אזיל", "אבא", "למיקטל", "נפשא"]) ∧
    (goesToAppease false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RavGoesToAppeaseTheButcher

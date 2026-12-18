import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 7b:13. The flags mark rain withheld on his account and increased prayer. The flags mark the word in Job and its sense in Jeremiah, “do not pray for this people and do not entreat me”. -/
namespace Talmud.ImpetuousPrayerForRain
open Catalog

def words : List String := ["מאי", "תקנתיה", "ירבה", "בתפלה", "שנאמר", "(איוב", "לו,", "לב)", "ויצו", "עליה", "במפגיע", "ואין", "פגיעה", "אלא", "תפלה", "שנאמר", "(ירמיהו", "ז,", "טז)", "ואתה", "אל", "תתפלל", "בעד", "העם", "הזה", "[וגו']", "ואל", "תפגע", "בי"]

abbrev remedy (withheldRain prays : Bool) := withheldRain && prays
abbrev pegiaIsPrayer (word jeremiahVerse : Bool) := word && jeremiahVerse


def participant (p : Person) : Bool :=
  if p = «book-of-job» then decide ((words.drop 5).take 3 = ["(איוב", "לו,", "לב)"]) else
  if p = «jeremiah» then decide ((words.drop 16).take 3 = ["(ירמיהו", "ז,", "טז)"]) else
  false

theorem textualCase (w : Bool) :
    (participant «book-of-job» = true ∧
     participant «jeremiah» = true) ∧
    (((words.drop 0).take 4 = ["מאי", "תקנתיה", "ירבה", "בתפלה"]) ∧
    (remedy true true = true ∧ remedy w false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (participant «book-of-job» = true ∧
     participant «jeremiah» = true) ∧
    (((words.drop 11).take 4 = ["ואין", "פגיעה", "אלא", "תפלה"]) ∧
    (pegiaIsPrayer true true = true ∧ pegiaIsPrayer w false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ImpetuousPrayerForRain

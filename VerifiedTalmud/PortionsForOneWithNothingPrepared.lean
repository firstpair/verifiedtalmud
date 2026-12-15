import VerifiedTalmud.Catalog
/-! 15b:13–14. The flags mark a holy day and a person who has food prepared. “Send portions to him for whom nothing is prepared, for this day is holy.” The flags mark Rabbi Eliezer’s view (ben Hyrcanus, the Tanna) and a festival. He holds festival joy is optional, not a mitzva; on the other view it is obligatory. -/
namespace Talmud.PortionsForOneWithNothingPrepared
open Catalog

def paragraph13 : List String := ["בשעת", "פטירתן", "אמר", "להם", "(נחמיה", "ח,", "י)", "לכו", "אכלו", "משמנים", "ושתו", "ממתקים", "ושלחו", "מנות", "לאין", "נכון", "לו", "כי", "קדוש", "היום", "לאדונינו", "ואל", "תעצבו", "כי", "חדות", "ה'", "היא", "מעוזכם"]
def paragraph14 : List String := ["אמר", "מר", "שמניחין", "חיי", "עולם", "ועוסקין", "בחיי", "שעה", "והא", "שמחת", "יום", "טוב", "מצוה", "היא", "רבי", "אליעזר", "לטעמיה", "דאמר", "שמחת", "יום", "טוב", "רשות"]

def words : List String := paragraph13 ++ paragraph14
abbrev sendPortion (holyDay prepared : Bool) : Bool := holyDay && !prepared
abbrev joyObligatory (eliezerView festival : Bool) : Bool := festival && !eliezerView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 42).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 9 = ["ושלחו", "מנות", "לאין", "נכון", "לו", "כי", "קדוש", "היום", "לאדונינו"]) ∧
    (sendPortion true p = !p ∧ sendPortion false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 42).take 8 = ["רבי", "אליעזר", "לטעמיה", "דאמר", "שמחת", "יום", "טוב", "רשות"]) ∧
    (joyObligatory true f = false ∧ joyObligatory false f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.PortionsForOneWithNothingPrepared

import VerifiedTalmud.Catalog
/-! 29b:1–3. The first flag says levirate betrothal is a full acquisition, the second that the two widows are sisters facing two brothers. Then each brother could betroth one sister and acquire her. The first flag says the betrothal is performed where levirate marriage is permitted, the second that a prohibition (the sister of the yevama) applies. Betrothal acts only in the permitted case, even on the view that it is a full acquisition. Beit Shammai appear only in an abbreviation. -/
namespace Talmud.LeviratePronouncementPermittedOnly
open Catalog

def paragraph1 : List String := ["ואי", "ס\"ד", "מאמר", "לב\"ש", "קונה", "קנין", "גמור", "זה", "יעשה", "מאמר", "ויקנה", "וזה", "יעשה", "מאמר", "ויקנה"]
def paragraph2 : List String := ["אלא", "מאי", "דוחה", "דחייה", "גמורה", "זה", "יעשה", "מאמר", "וידחה", "וזה", "יעשה", "מאמר", "וידחה"]
def paragraph3 : List String := ["אלא", "מאי", "אית", "לך", "למימר", "מאמר", "דהתירא", "דחי", "דאיסורא", "לא", "דחי", "ה\"נ", "מאמר", "אפילו", "למ\"ד", "מאמר", "קונה", "קנין", "גמור", "מאמר", "דהתירא", "קני", "דאיסורא", "לא", "קני"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev bothCouldAcquire (fullAcquisition sisters : Bool) := fullAcquisition && sisters
abbrev pronouncementActs (permitted forbidden : Bool) := permitted && !forbidden

theorem textualCase (f : Bool) :
    ((words.drop 7).take 8 = ["זה", "יעשה", "מאמר", "ויקנה", "וזה", "יעשה", "מאמר", "ויקנה"]) ∧
    (bothCouldAcquire f true = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 47).take 6 = ["מאמר", "דהתירא", "קני", "דאיסורא", "לא", "קני"]) ∧
    (pronouncementActs true f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.LeviratePronouncementPermittedOnly

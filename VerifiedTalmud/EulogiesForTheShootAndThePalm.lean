import VerifiedTalmud.Catalog
/-! 25b:2–3. The eulogy opens: the shoot of the ancients ascended from Babylonia, and with it the book of wars (the English explains these as Rabba bar Rav Huna and Rav Hamnuna, unnamed in the Hebrew). The flags mark the ascent from Babylonia and the book carried with it. Date palms are told to bow their heads over a righteous man like a palm, and the mourners make nights like days for one who made nights like days. Ravina is left unnamed: the catalog does not settle which Ravina this is. The flags mark night study and righteousness. -/
namespace Talmud.EulogiesForTheShootAndThePalm
open Catalog

def paragraph2 : List String := ["פתח", "עליה", "ההוא", "ינוקא", "גזע", "ישישים", "עלה", "מבבל", "ועמו", "ספר", "מלחמות", "קאת", "וקפוד", "הוכפלו", "לראות", "בשוד", "ושבר", "הבא", "משנער", "קצף", "על", "עולמו", "וחמס", "ממנו", "נפשות", "ושמח", "בהם", "ככלה", "חדשה", "רוכב", "ערבות", "שש", "ושמח", "בבא", "אליו", "נפש", "נקי", "וצדיק"]
def paragraph3 : List String := ["כי", "נח", "נפשיה", "דרבינא", "פתח", "עליה", "ההוא", "ספדנא", "תמרים", "הניעו", "ראש", "על", "צדיק", "כתמר", "נשים", "לילות", "כימים", "[על", "משים", "לילות", "כימים]"]

def words : List String := paragraph2 ++ paragraph3
abbrev ascended (fromBabylon withBook : Bool) : Bool := fromBabylon && withBook
abbrev weepAtNight (studiedAtNight righteous : Bool) : Bool := studiedAtNight && righteous

theorem textualCase (b : Bool) :
    ((words.drop 4).take 7 = ["גזע", "ישישים", "עלה", "מבבל", "ועמו", "ספר", "מלחמות"]) ∧
    (ascended true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (r : Bool) :
    ((words.drop 46).take 6 = ["תמרים", "הניעו", "ראש", "על", "צדיק", "כתמר"]) ∧
    (weepAtNight true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.EulogiesForTheShootAndThePalm

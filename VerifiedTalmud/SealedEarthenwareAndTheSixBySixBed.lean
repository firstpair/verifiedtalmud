import VerifiedTalmud.Catalog
/-! 84b:3–4. The first flag says the vessel is earthenware, the second that it was designated for one’s menstruating wife. Even so designated, a sealed earthenware vessel is pure. The numbers are the kinds on the four sides and in the middle: five in all. -/
namespace Talmud.SealedEarthenwareAndTheSixBySixBed
open Catalog

def paragraph3 : List String := ["רבא", "אמר", "מדרס", "כלי", "חרס", "טהור", "מהכא", "(במדבר", "יט,", "טו)", "וכל", "כלי", "פתוח", "אשר", "אין", "צמיד", "פתיל", "עליו", "הא", "יש", "צמיד", "פתיל", "עליו", "טהור", "הוא", "מי", "לא", "עסקינן", "דיחדינהו", "לאשתו", "נדה", "וקאמר", "רחמנא", "טהור:"]
def paragraph4 : List String := ["מתני׳", "מנין", "לערוגה", "שהיא", "ששה", "על", "ששה", "טפחים", "שזורעין", "בתוכה", "חמשה", "זרעונין", "ד'", "על", "ד'", "רוחות", "הערוגה", "ואחת", "באמצע", "שנא'", "(ישעיהו", "סא,", "יא)", "כי", "כארץ", "תוציא", "צמחה", "וכגנה", "זרועיה", "תצמיח", "זרעה", "לא", "נאמר", "אלא", "זרועיה:"]

def words : List String := paragraph3 ++ paragraph4
abbrev treadingImpure (earthenware designatedForNidda : Bool) := !earthenware && designatedForNidda
abbrev seedKinds (sides middle : Nat) : Nat := sides + middle

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["רבא", "אמר", "מדרס"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 18).take 7 = ["הא", "יש", "צמיד", "פתיל", "עליו", "טהור", "הוא"]) ∧
    (treadingImpure true n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (s m : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 38).take 8 = ["ששה", "על", "ששה", "טפחים", "שזורעין", "בתוכה", "חמשה", "זרעונין"]) ∧
    (s = 4 → m = 1 → seedKinds s m = 5) := by
  refine ⟨by decide, ?_⟩
  unfold seedKinds
  omega

end Talmud.SealedEarthenwareAndTheSixBySixBed

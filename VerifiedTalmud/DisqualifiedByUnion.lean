import VerifiedTalmud.Catalog
/-! 68b:12–13. The flag records that marriage can take effect between the two. Unions liable to karet lack it. The second flag marks the separate derivation Rabbi Yoḥanan reports in Rabbi Yishmael’s name. -/
namespace Talmud.DisqualifiedByUnion
open Catalog

def paragraph12 : List String := ["ואימא", "נבעלה", "לפסול", "לה", "חייבי", "כריתות", "כי", "תהיה", "אמר", "רחמנא", "הנך", "דאית", "בהו", "הויה", "חייבי", "כריתות", "לאו", "בני", "הויה"]
def paragraph13 : List String := ["אי", "הכי", "עובד", "כוכבים", "ועבד", "לא", "ליפסלו", "הנך", "פסלי", "מדרבי", "ישמעאל", "דא\"ר", "יוחנן", "משום", "רבי", "ישמעאל", "מנין", "לעובד", "כוכבים", "ועבד", "שבא", "על", "בת", "ישראל", "ועל", "כהנת", "ולויה", "שפסלוה", "שנאמר", "(ויקרא", "כב,", "יג)", "ובת", "כהן", "כי", "תהיה", "אלמנה", "וגרושה", "וגו'"]

def words : List String := paragraph12 ++ paragraph13
abbrev fromVerse (canMarry : Bool) := canMarry
abbrev disqualifies (canMarry ishmaelRule : Bool) := canMarry || ishmaelRule

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 1 = ["יוחנן"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 29).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 10).take 9 = ["הנך", "דאית", "בהו", "הויה", "חייבי", "כריתות", "לאו", "בני", "הויה"]) ∧
    (fromVerse m = false ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 35).take 12 = ["מנין", "לעובד", "כוכבים", "ועבד", "שבא", "על", "בת", "ישראל", "ועל", "כהנת", "ולויה", "שפסלוה"]) ∧
    (disqualifies false r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.DisqualifiedByUnion

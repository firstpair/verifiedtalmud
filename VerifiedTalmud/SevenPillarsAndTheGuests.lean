import VerifiedTalmud.Catalog
/-! 38a:15–16. The baraita reads the verse about wisdom’s house as the creation of the world; the invited guests are Adam and Eve. Code the wings as 1 and the chair as 2; the flag marks the later stage. -/
namespace Talmud.SevenPillarsAndTheGuests
open Catalog

def paragraph15 : List String := ["חכמת", "בנתה", "ביתה", "זו", "מידתו", "של", "הקב\"ה", "שברא", "את", "כל", "העולם", "כולו", "בחכמה", "חצבה", "עמודיה", "שבעה", "אלו", "שבעת", "ימי", "בראשית", "טבחה", "טבחה", "מסכה", "יינה", "אף", "ערכה", "שולחנה", "אלו", "ימים", "ונהרות", "וכל", "צורכי", "עולם", "שלחה", "נערותיה", "תקרא", "זה", "אדם", "וחוה"]
def paragraph16 : List String := ["על", "גפי", "מרומי", "קרת", "רבה", "בר", "בר", "חנה", "רמי", "כתיב", "על", "גפי", "וכתיב", "על", "כסא", "בתחלה", "על", "גפי", "ולבסוף", "על", "כסא"]

def words : List String := paragraph15 ++ paragraph16
abbrev pillarsMatchDays (pillars days : Nat) : Bool := pillars == days
abbrev seat (later : Bool) (wings chair : Nat) : Nat := if later then chair else wings

def inPassage (p : Person) : Bool :=
  if p = «adam» then decide ((words.drop 37).take 2 = ["אדם", "וחוה"]) else
  if p = «eve» then decide ((words.drop 38).take 1 = ["וחוה"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 43).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase  :
    (inPassage «adam» = true ∧
     inPassage «eve» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 13).take 7 = ["חצבה", "עמודיה", "שבעה", "אלו", "שבעת", "ימי", "בראשית"]) ∧
    (pillarsMatchDays 7 7 = true ∧ pillarsMatchDays 7 6 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «adam» = true ∧
     inPassage «eve» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 54).take 6 = ["בתחלה", "על", "גפי", "ולבסוף", "על", "כסא"]) ∧
    (seat false 1 2 = 1 ∧ seat true 1 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevenPillarsAndTheGuests

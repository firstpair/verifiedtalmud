import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 37a:3. Rabbi learns from “when I call the name of the Lord, ascribe greatness”: Moses told Israel to answer with praise. The flags mark a mention, a mention of a righteous man, and whether the name is God’s. “The memory of the righteous is a blessing”: the prophet blesses the righteous of the worlds at the mention of a righteous man, and all the more so the Holy One. -/
namespace Talmud.PraiseWhenTheNameIsMentioned
open Catalog

def words : List String := ["והן", "עונין", "אחריו", "תניא", "רבי", "אומר", "(דברים", "לב,", "ג)", "כי", "שם", "ה'", "אקרא", "הבו", "גודל", "לאלהינו", "אמר", "להם", "משה", "לישראל", "בשעה", "שאני", "מזכיר", "שמו", "של", "הקב\"ה", "אתם", "הבו", "גודל", "חנניה", "בן", "אחי", "ר'", "יהושע", "אומר", "(משלי", "י,", "ז)", "זכר", "צדיק", "לברכה", "אמר", "להם", "נביא", "לישראל", "בשע'", "שאני", "מזכיר", "צדיק", "עולמים", "אתם", "תנו", "ברכה"]

abbrev respond (nameMentioned righteousMentioned isGodsName : Bool) := (nameMentioned && isGodsName) || (righteousMentioned && !isGodsName)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 4).take 1 = ["רבי"]) else
  if p = «moses» then decide ((words.drop 18).take 1 = ["משה"]) else
  if p = «hananyah-nephew-of-rabbi-yehoshua» then decide ((words.drop 29).take 5 = ["חנניה", "בן", "אחי", "ר'", "יהושע"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «moses» = true ∧
     inPassage «hananyah-nephew-of-rabbi-yehoshua» = true ∧
     (words.drop 26).take 3 = ["אתם", "הבו", "גודל"]) ∧
    (respond true r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (n g : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «moses» = true ∧
     inPassage «hananyah-nephew-of-rabbi-yehoshua» = true ∧
     (words.drop 38).take 3 = ["זכר", "צדיק", "לברכה"]) ∧
    (respond n true false = true ∧ respond false false g = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases g <;> decide

end Talmud.PraiseWhenTheNameIsMentioned

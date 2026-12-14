import VerifiedTalmud.Catalog
/-! 14a:21–23. The second flag is a brim as thin as lily petals; the next paragraph adds that the circumference is measured from inside. A ritual bath holds forty se’a, as the Gemara goes on to recall. -/
namespace Talmud.SolomonsSeaAndOneHundredFiftyBaths
open Catalog

def paragraph21 : List String := ["אמר", "רב", "פפא", "שפתו", "שפת", "פרח", "שושן", "כתיב", "ביה", "דכתיב", "(מלכים", "א", "ז,", "כו)", "ועביו", "טפח", "ושפתו", "כמעשה", "כוס", "פרח", "שושן", "אלפים", "בת", "יכיל"]
def paragraph22 : List String := ["והאיכא", "משהו", "כי", "קא", "חשיב", "מגואי", "קא", "חשיב"]
def paragraph23 : List String := ["תניא", "רבי", "חייא", "ים", "שעשה", "שלמה", "היה", "מחזיק", "מאה", "וחמשים", "מקוה", "טהרה", "מכדי", "מקוה", "כמה", "הוי", "ארבעים", "סאה", "כדתניא", "(ויקרא", "טו,", "טז)", "ורחץ", "(את", "בשרו)"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
abbrev ratioHolds (measuredInside brimThin : Bool) := measuredInside || brimThin

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 33).take 2 = ["רבי", "חייא"]) else
  if p = «king-solomon» then decide ((words.drop 37).take 1 = ["שלמה"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 3).take 6 = ["שפתו", "שפת", "פרח", "שושן", "כתיב", "ביה"]) ∧
    (ratioHolds false true = true ∧ ratioHolds true false = true ∧ ratioHolds false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (baths seah : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 35).take 9 = ["ים", "שעשה", "שלמה", "היה", "מחזיק", "מאה", "וחמשים", "מקוה", "טהרה"]) ∧
    (baths = 150 → seah = 40 → baths * seah = 6000) := by
  refine ⟨by decide, ?_⟩
  intro h1 h2
  subst h1
  subst h2
  rfl

end Talmud.SolomonsSeaAndOneHundredFiftyBaths

import VerifiedTalmud.Catalog
/-! 8a:9–12. The baraita lists three, the fish, man and the snake; Rav Dimi gives the reason, that the Divine Presence spoke with them. Animals are numbered: 0 chicken (21 days), 1 dog (50), 2 cat (52), 3 pig (60), as the baraita lists them. -/
namespace Talmud.FaceToFaceAndGestationPeriods
open Catalog

def paragraph9 : List String := ["כל", "שתשמישו", "ועיבורו", "שוה", "יולדים", "ומגדלים", "זה", "מזה", "הכל", "משמשין", "פנים", "כנגד", "עורף", "חוץ", "משלשה", "שמשמשין", "פנים", "כנגד", "פנים", "ואלו", "הן", "דג", "ואדם", "ונחש"]
def paragraph10 : List String := ["ומ\"ש", "הני", "תלתא", "כי", "אתא", "רב", "דימי", "אמרי", "במערבא", "הואיל", "ודיברה", "עמהם", "שכינה"]
def paragraph11 : List String := ["תנא", "גמל", "אחור", "כנגד", "אחור:"]
def paragraph12 : List String := ["ת\"ר", "תרנגולת", "לעשרים", "ואחד", "יום", "וכנגדה", "באילן", "לוז", "כלב", "לחמשים", "יום", "וכנגדו", "באילן", "תאינה", "חתול", "לחמשים", "ושנים", "יום", "וכנגדו", "באילן", "תות", "חזיר", "לששים", "יום", "כנגדו", "באילן", "תפוח", "שועל", "וכל", "מיני", "שרצים", "ששה", "חדשים", "וכנגדם", "באילן", "תבואה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev faceToFace : List String := ["דג", "אדם", "נחש"]
abbrev gestation (animal : Nat) : Nat := if animal = 0 then 21 else if animal = 1 then 50 else if animal = 2 then 52 else 60

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 29).take 2 = ["רב", "דימי"]) else
  false

theorem textualCase  :
    (inPassage «rav-dimi» = true ∧
     (words.drop 13).take 6 = ["חוץ", "משלשה", "שמשמשין", "פנים", "כנגד", "פנים"]) ∧
    (faceToFace.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-dimi» = true ∧
     (words.drop 50).take 3 = ["כלב", "לחמשים", "יום"] ∧
     (words.drop 56).take 4 = ["חתול", "לחמשים", "ושנים", "יום"]) ∧
    (gestation 2 = gestation 1 + 2 ∧ gestation 0 = 21 ∧ gestation 3 = 60) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FaceToFaceAndGestationPeriods

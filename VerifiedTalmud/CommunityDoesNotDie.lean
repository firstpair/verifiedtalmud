import VerifiedTalmud.Catalog
/-! 15b:5–6. The first flag says the proof comes from “instead of your fathers shall be your sons”, the second that the offering belongs to an individual. If the verse were the source it would also prove that an individual does not die, which is false. So Rav Pappa’s rule that a community does not die must come from elsewhere. The first flag says the offering is communal, the second that some of its donors have died. The goats bought from the Temple treasury are offered even though some contributors have died. An individual sin offering whose owner has died is not offered. -/
namespace Talmud.CommunityDoesNotDie
open Catalog

def paragraph5 : List String := ["מנא", "ליה", "לרב", "פפא", "הא", "אי", "נימא", "משום", "דכתיב", "(תהלים", "מה,", "יז)", "תחת", "אבותיך", "יהיו", "בניך", "אי", "הכי", "אפי'", "יחיד", "נמי"]
def paragraph6 : List String := ["אלא", "היינו", "טעמא", "שאין", "הציבור", "מתים", "משעירי", "רגלים", "וראשי", "חדשים", "דאמר", "רחמנא", "אייתינהו", "מתרומת", "הלשכה", "ודלמא", "מתו", "מרייהו", "דהני", "זוזי", "אלא", "לאו", "ש\"מ", "אין", "הצבור", "מתים"]

def words : List String := paragraph5 ++ paragraph6
abbrev provesNoDeath (fromVerse individual : Bool) : Bool := fromVerse || !individual
abbrev offered (communal ownerDied : Bool) : Bool := communal || !ownerDied

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["לרב", "פפא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 9 = ["מנא", "ליה", "לרב", "פפא", "הא", "אי", "נימא", "משום", "דכתיב"]) ∧
    (provesNoDeath true i = true ∧ provesNoDeath false true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 24).take 5 = ["שאין", "הציבור", "מתים", "משעירי", "רגלים"]) ∧
    (offered true d = true ∧ offered false true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.CommunityDoesNotDie

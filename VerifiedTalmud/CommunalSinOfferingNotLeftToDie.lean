import VerifiedTalmud.Catalog
/-! 50a:4–5. As saying what qualified Aaron to enter, his bringing of a bull, and not that he enters with a bull. Ravin bar Rav Adda tells Rava that his students cite Rav Amram: it is a communal sin-offering, and such an offering is not left to die. -/
namespace Talmud.CommunalSinOfferingNotLeftToDie
open Catalog

def paragraph4 : List String := ["ואידך", "במה", "הוכשר", "אהרן", "לבא", "אל", "הקדש", "בפר", "בן", "בקר", "לחטאת"]
def paragraph5 : List String := ["ותיפוק", "ליה", "דחטאת", "שמתו", "בעליה", "היא", "וחטאת", "שמתו", "בעליה", "למיתה", "אזלא", "א\"ל", "רבין", "בר", "רב", "אדא", "לרבא", "אמרי", "תלמידיך", "אמר", "רב", "עמרם", "חטאת", "צבור", "היא", "ולא", "למיתה", "אזלא"]

def words : List String := paragraph4 ++ paragraph5
abbrev bloodIsBull (verseOfEntering readAsQualifying : Bool) := verseOfEntering && !readAsQualifying
abbrev leftToDie (ownerDied communal : Bool) := ownerDied && !communal

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 2).take 2 = ["הוכשר", "אהרן"]) else
  if p = «ravin-b-rav-adda» then decide ((words.drop 23).take 4 = ["רבין", "בר", "רב", "אדא"]) else
  if p = «rava» then decide ((words.drop 27).take 1 = ["לרבא"]) else
  if p = «rav-amram» then decide ((words.drop 30).take 3 = ["אמר", "רב", "עמרם"]) else
  false

theorem textualCase (q : Bool) :
    (inPassage «aaron» = true ∧
     inPassage «ravin-b-rav-adda» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-amram» = true ∧
     (words.drop 1).take 10 = ["במה", "הוכשר", "אהרן", "לבא", "אל", "הקדש", "בפר", "בן", "בקר", "לחטאת"]) ∧
    (bloodIsBull true q = true ↔ q = false) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence (c : Bool) :
    (inPassage «aaron» = true ∧
     inPassage «ravin-b-rav-adda» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-amram» = true ∧
     (words.drop 18).take 4 = ["שמתו", "בעליה", "למיתה", "אזלא"] ∧
     (words.drop 33).take 6 = ["חטאת", "צבור", "היא", "ולא", "למיתה", "אזלא"]) ∧
    (leftToDie true c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CommunalSinOfferingNotLeftToDie

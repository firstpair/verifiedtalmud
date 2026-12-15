import VerifiedTalmud.Catalog
/-! 91b:16–17. The first flag says the objection is the mother’s, the second that it is the son’s own. He disclaimed only his mother’s objection; an objection of his own he implicitly guaranteed, so only hers can stand. Rami bar Ḥama thought the son stands in his mother’s place; Rava answers that whatever he did not guarantee of hers, he guaranteed against himself, so his own objection fails. -/
namespace Talmud.SonContestsHisMothersKetubba
open Catalog

def paragraph16 : List String := ["ההוא", "גברא", "דזבנה", "לכתובתה", "דאימיה", "בטובת", "הנאה", "וא\"ל", "אי", "אתיא", "אם", "ומערערא", "לא", "מפצינא", "לך"]
def paragraph17 : List String := ["שכיבא", "אימיה", "ולא", "איערערא", "ואתא", "איהו", "וקא", "מערער", "סבר", "רמי", "בר", "חמא", "למימר", "איהו", "במקום", "אימיה", "קאי", "א\"ל", "רבא", "נהי", "דאחריות", "דידה", "לא", "קביל", "עליה", "אחריות", "דידיה", "מי", "לא", "קביל"]

def words : List String := paragraph16 ++ paragraph17
abbrev contestValid (byMother byHimself : Bool) : Bool := byMother && !byHimself
abbrev sonStandsForMother (sage : Person) : Bool := decide (sage = «rami-b-hama»)

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 23).take 4 = ["סבר", "רמי", "בר", "חמא"]) else
  if p = «rava» then decide ((words.drop 33).take 2 = ["רבא", "נהי"]) else
  false

theorem textualCase (m h : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 7 = ["אי", "אתיא", "אם", "ומערערא", "לא", "מפצינא", "לך"]) ∧
    (contestValid m h = true ↔ m = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases h <;> decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 34).take 11 = ["נהי", "דאחריות", "דידה", "לא", "קביל", "עליה", "אחריות", "דידיה", "מי", "לא", "קביל"]) ∧
    (sonStandsForMother «rami-b-hama» = true ∧ sonStandsForMother «rava» = false ∧ contestValid false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SonContestsHisMothersKetubba

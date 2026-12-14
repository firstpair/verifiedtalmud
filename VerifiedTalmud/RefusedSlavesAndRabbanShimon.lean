import VerifiedTalmud.Catalog
/-! 39b:11–13. The first flag marks Rabban Shimon ben Gamliel’s view (taken to be the second of that name, the Tanna of the baraita), the second the recipient’s refusal. On his view the refusal stands and the recipient does not acquire; without refusal he does. Ravina cites this view to explain the incident in Caesarea. With the flags as above: on the first Tanna’s view he acquires even if he stands and shouts his refusal. -/
namespace Talmud.RefusedSlavesAndRabbanShimon
open Catalog

def paragraph11 : List String := ["ודלמא", "שאני", "התם", "דקאמר", "כתבו"]
def paragraph12 : List String := ["אלא", "אמר", "רבינא", "משום", "כבודו", "דרשב\"ג", "דהכא", "דתניא", "הכותב", "נכסיו", "לאחרים", "והיו", "בהן", "עבדים", "ואמר", "הלה", "אי", "אפשי", "בהן", "אם", "היה", "רבו", "שני", "כהן", "הרי", "אלו", "אוכלין", "בתרומה", "רבן", "שמעון", "בן", "גמליאל", "אומר", "כיון", "שאמר", "הלה", "אי", "אפשי", "בהן", "כבר", "זכו", "בהן", "יורשין"]
def paragraph13 : List String := ["והוינן", "בה", "לת\"ק", "אפילו", "עומד", "וצווח"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev recipientAcquires (rsbgView refused : Bool) := !(rsbgView && refused)

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 5).take 3 = ["אלא", "אמר", "רבינא"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 33).take 5 = ["רבן", "שמעון", "בן", "גמליאל", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 44).take 4 = ["כבר", "זכו", "בהן", "יורשין"]) ∧
    (recipientAcquires true true = false ∧ recipientAcquires true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 51).take 3 = ["אפילו", "עומד", "וצווח"]) ∧
    (recipientAcquires false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RefusedSlavesAndRabbanShimon

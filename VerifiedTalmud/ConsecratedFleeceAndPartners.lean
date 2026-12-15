import VerifiedTalmud.Catalog
/-! 135a:19–21. The flags mark fleece that lacks only shearing and giving, and fleece that also needs redemption. Rava reads “the first fleece of your flock you shall give him” as excluding fleece that still needs redemption. The flags mark Rabbi Ilai’s view and joint ownership. The Rabbis obligate partners; Rabbi Ilai exempts them from “your flock”. Rabbi Ilai in this baraita is the Tanna Rabbi Ilai (i). -/
namespace Talmud.ConsecratedFleeceAndPartners
open Catalog

def paragraph19 : List String := ["רבא", "אמר", "במקדיש", "גיזה", "עצמה", "סד\"א", "ליגזוז", "וליפרוק", "וליתיב", "ליה"]
def paragraph20 : List String := ["אמר", "קרא", "(דברים", "יח,", "ד)", "גז", "צאנך", "תתן", "לו", "מי", "שאין", "מחוסר", "אלא", "גזיזה", "ונתינה", "יצא", "זה", "שמחוסר", "גזיזה", "פדייה", "ונתינה"]
def paragraph21 : List String := ["אלא", "צאנך", "למאי", "אתא", "לכדתניא", "בהמת", "השותפים", "חייב", "בראשית", "הגז", "ור'", "אלעאי", "פוטר", "מ\"ט", "דר'", "אלעאי", "אמר", "קרא", "צאנך", "ולא", "של", "שותפות"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev firstShearingDue (lacksOnlyShearingAndGiving needsRedemption : Bool) : Bool := lacksOnlyShearingAndGiving && !needsRedemption
abbrev partnershipObligated (ilaiView partnership : Bool) : Bool := !(ilaiView && partnership)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  if p = «rabbi-ilai-(i)» then decide ((words.drop 42).take 1 = ["אלעאי"]) else
  false

theorem textualCase (o r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-ilai-(i)» = true ∧
     (words.drop 19).take 6 = ["מי", "שאין", "מחוסר", "אלא", "גזיזה", "ונתינה"]) ∧
    (firstShearingDue o r = true ↔ o = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases r <;> decide

theorem consequence (i p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-ilai-(i)» = true ∧
     (words.drop 41).take 3 = ["ור'", "אלעאי", "פוטר"]) ∧
    (partnershipObligated i p = true ↔ i = false ∨ p = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases p <;> decide

end Talmud.ConsecratedFleeceAndPartners

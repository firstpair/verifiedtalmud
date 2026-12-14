import VerifiedTalmud.Catalog
/-! 52b:12–13. Rabbi holds that the declaration rests on the levirate bond that the release removed. The Sages hold that it stands alone. A true flag means he betrothed her “by the levirate bond”. A false flag means “by the levirate declaration”, where all agree that a bill of divorce is needed. -/
namespace Talmud.BetrothalAfterHalitza
open Catalog

def paragraph12 : List String := ["אלא", "אמר", "אביי", "הכא", "במאי", "עסקינן", "כגון", "דאמר", "לה", "התקדשי", "לי", "במאמר", "יבמין", "רבי", "סבר", "מאמר", "עילוי", "זיקה", "קא", "רמי", "ואתאי", "חליצה", "אפקעתה", "לזיקה", "ורבנן", "סברי", "האי", "לחודיה", "קאי", "והאי", "לחודיה", "קאי", "מעיקרא", "אילו", "אמר", "לה", "התקדשי", "לי", "במאמר", "יבמין", "מי", "לא", "מהני", "השתא", "נמי", "מהני"]
def paragraph13 : List String := ["רבא", "אמר", "אי", "דאמר", "לה", "במאמר", "יבמין", "כולי", "עלמא", "לא", "פליגי", "דמהניא", "והכא", "במאי", "עסקינן", "כגון", "דאמר", "לה", "התקדשי", "לי", "בזיקת", "יבמין", "רבי", "סבר"]

def words : List String := paragraph12 ++ paragraph13
abbrev takesEffect (standsAlone : Bool) := standsAlone
abbrev rabbiNeedsGet (bondFormula : Bool) := !bondFormula
abbrev sagesNeedGet (_bondFormula : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 46).take 2 = ["רבא", "אמר"]) else
  if p = «rabi» then decide ((words.drop 13).take 2 = ["רבי", "סבר"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 15).take 5 = ["מאמר", "עילוי", "זיקה", "קא", "רמי"] ∧
     (words.drop 26).take 6 = ["האי", "לחודיה", "קאי", "והאי", "לחודיה", "קאי"]) ∧
    (takesEffect a = takesEffect b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (z : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 51).take 7 = ["במאמר", "יבמין", "כולי", "עלמא", "לא", "פליגי", "דמהניא"]) ∧
    (rabbiNeedsGet z ≠ sagesNeedGet z ↔ z = true) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

end Talmud.BetrothalAfterHalitza

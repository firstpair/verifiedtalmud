import VerifiedTalmud.Catalog
/-! 107b:1–2. The first flag marks Ulla’s view, the second that only the levirate bond is at stake; on the first view only betrothal and consummation can be refused, but Ulla lets her refuse the bond too, since refusal uproots the first marriage. The first flag marks refusal of the husband, the second refusal of the yavam; after refusing the yavam she is forbidden to the father, since when she fell to him she looked like his daughter-in-law. Rava cites this against Ulla. -/
namespace Talmud.RefusalOfTheLeviratebond
open Catalog

def paragraph1 : List String := ["ומציא", "עקרא", "אלא", "ביאה", "ומאמר", "דהוא", "קעביד", "מציא", "עקרא", "זיקה", "דרחמנא", "רמא", "עלה", "לא", "מציא", "עקרא", "עולא", "אמר", "ממאנת", "אף", "לזיקתו", "מאי", "טעמא", "נישואי", "קמאי", "קא", "עקרא"]
def paragraph2 : List String := ["איתיביה", "רבא", "לעולא", "כל", "שיכולה", "למאן", "ולא", "מיאנה", "צרתה", "חולצת", "ולא", "מתייבמת", "ואמאי", "תמאן", "השתא", "ותעקרינהו", "לנישואי", "קמאי", "ותתייבם", "צרתה", "צרת", "ערוה", "שאני", "דתני", "רמי", "בר", "יחזקאל", "מיאנה", "בבעל", "מותרת", "לאביו", "ביבם", "אסורה", "לאביו"]

def words : List String := paragraph1 ++ paragraph2
abbrev canRefuseBond (followsUlla bondOnly : Bool) := !bondOnly || followsUlla
abbrev permittedToFatherInLaw (refusedHusband refusedYavam : Bool) := refusedHusband && !refusedYavam

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 16).take 3 = ["עולא", "אמר", "ממאנת"]) else
  if p = «rava» then decide ((words.drop 27).take 3 = ["איתיביה", "רבא", "לעולא"]) else
  if p = «rami-b-yechezkel» then decide ((words.drop 50).take 4 = ["דתני", "רמי", "בר", "יחזקאל"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rava» = true ∧
     inPassage «rami-b-yechezkel» = true ∧
     (words.drop 16).take 5 = ["עולא", "אמר", "ממאנת", "אף", "לזיקתו"]) ∧
    (canRefuseBond true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (h : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rava» = true ∧
     inPassage «rami-b-yechezkel» = true ∧
     (words.drop 54).take 7 = ["מיאנה", "בבעל", "מותרת", "לאביו", "ביבם", "אסורה", "לאביו"]) ∧
    (permittedToFatherInLaw h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.RefusalOfTheLeviratebond

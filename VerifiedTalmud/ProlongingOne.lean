import VerifiedTalmud.Catalog
/-! 13b:14–15. The flag records lengthening the word “one.” The conditions added by Rav Aḥa bar Yaakov and Rav Ashi are not modeled. Count above, below and the four winds. -/
namespace Talmud.ProlongingOne
open Catalog

def paragraph14 : List String := ["תניא", "סומכוס", "אומר", "כל", "המאריך", "באחד", "מאריכין", "לו", "ימיו", "ושנותיו", "אמר", "רב", "אחא", "בר", "יעקב", "ובדלי\"ת", "אמר", "רב", "אשי", "ובלבד", "שלא", "יחטוף", "בחי\"ת"]
def paragraph15 : List String := ["ר'", "ירמיה", "הוה", "יתיב", "קמיה", "דר'", "[חייא", "בר", "אבא]", "חזייה", "דהוה", "מאריך", "טובא", "א\"ל", "כיון", "דאמליכתיה", "למעלה", "ולמטה", "ולארבע", "רוחות", "השמים", "תו", "לא", "צריכת:"]

def words : List String := paragraph14 ++ paragraph15
abbrev rewarded (prolongs : Bool) := prolongs

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 1).take 1 = ["סומכוס"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 12).take 3 = ["אחא", "בר", "יעקב"]) else
  if p = «rav-ashi» then decide ((words.drop 18).take 1 = ["אשי"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 24).take 1 = ["ירמיה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «sumkhos» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 3).take 7 = ["כל", "המאריך", "באחד", "מאריכין", "לו", "ימיו", "ושנותיו"]) ∧
    (rewarded p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (up down winds : Nat) :
    (inPassage «sumkhos» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 39).take 5 = ["למעלה", "ולמטה", "ולארבע", "רוחות", "השמים"]) ∧
    (up = 1 → down = 1 → winds = 4 → up + down + winds = 6) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ProlongingOne

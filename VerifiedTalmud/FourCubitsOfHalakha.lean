import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8a:17–18. Rank 2 is given to gates distinguished in halakha and rank 1 to synagogues and study halls. Record the attribution and the number stated. -/
namespace Talmud.FourCubitsOfHalakha
open Catalog

def paragraph17 : List String := ["אמר", "ליה", "הכי", "אמר", "רב", "חסדא", "מאי", "דכתי'", "(תהלים", "פז,", "ב)", "אוהב", "ה'", "שערי", "ציון", "מכל", "משכנות", "יעקב", "אוהב", "ה'", "שערים", "המצויינים", "בהלכה", "יותר", "מבתי", "כנסיות", "ומבתי", "מדרשות"]
def paragraph18 : List String := ["והיינו", "דאמר", "ר'", "חייא", "בר", "אמי", "משמיה", "דעולא", "מיום", "שחרב", "בית", "המקדש", "אין", "לו", "להקב\"ה", "בעולמו", "אלא", "ארבע", "אמות", "של", "הלכה", "בלבד."]

def words : List String := paragraph17 ++ paragraph18
abbrev rank (gatesOfHalakha : Bool) : Nat := if gatesOfHalakha then 2 else 1
abbrev citedFrom (p : Person) : Option Person := if p = «rav-hiyya-b-ami» then some «ulla» else none
abbrev cubitsOfHalakha : Nat := 4

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 4).take 2 = ["רב", "חסדא"]) else
  if p = «rav-hiyya-b-ami» then decide ((words.drop 31).take 3 = ["חייא", "בר", "אמי"]) else
  if p = «ulla» then decide ((words.drop 35).take 1 = ["דעולא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-hiyya-b-ami» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 23).take 5 = ["יותר", "מבתי", "כנסיות", "ומבתי", "מדרשות"]) ∧
    (rank g < rank true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-hiyya-b-ami» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 31).take 5 = ["חייא", "בר", "אמי", "משמיה", "דעולא"]) ∧
    (citedFrom «rav-hiyya-b-ami» = some «ulla» ∧ cubitsOfHalakha = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourCubitsOfHalakha

import VerifiedTalmud.Catalog
/-! 26b:11–13. The input is where the coins were found. Rabbi Elazar says that even coins lying on the table belong to the finder, as do coins found before the changer. The Amora Rabbi Elazar of the Bavli is taken to be Rabbi Elazar ben Pedat. Rava explains that the mishna troubled Rabbi Elazar: since it gives the changer only coins between the stool and the changer, and does not say “on the table”, coins on the table go to the finder. -/
namespace Talmud.CoinsOnTheMoneyChangersTable
open Catalog

def paragraph11 : List String := ["גמ׳", "אמר", "רבי", "אלעזר", "אפילו", "מונחין", "על", "גבי", "שולחן"]
def paragraph12 : List String := ["תנן", "לפני", "שולחני", "הרי", "אלו", "שלו", "הא", "על", "גבי", "שולחן", "דשולחני", "אימא", "סיפא", "בין", "הכסא", "ולשולחני", "של", "שולחני", "הא", "על", "גבי", "שולחן", "שלו", "אלא", "מהא", "ליכא", "למשמע", "מינה"]
def paragraph13 : List String := ["ורבי", "אלעזר", "הא", "מנא", "ליה", "אמר", "רבא", "מתניתין", "קשיתיה", "מאי", "אריא", "דתני", "בין", "הכסא", "לשולחני", "של", "שולחני", "ליתני", "על", "שולחן", "אי", "נמי", "מצא", "בשולחנות", "כדקתני", "רישא", "מצא", "בחנות", "שלו", "אלא", "ש\"מ", "אפי'", "מונחין", "על", "גבי", "שולחן", "הרי", "אלו", "שלו:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev owner (place : String) : String := if place = "between the stool and the changer" then "changer" else "finder"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 3 = ["אמר", "רבי", "אלעזר"]) else
  if p = «rava» then decide ((words.drop 42).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rava» = true ∧
     (words.drop 1).take 8 = ["אמר", "רבי", "אלעזר", "אפילו", "מונחין", "על", "גבי", "שולחן"]) ∧
    (owner "on the table" = "finder" ∧ owner "before the changer" = "finder") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rava» = true ∧
     (words.drop 46).take 8 = ["מאי", "אריא", "דתני", "בין", "הכסא", "לשולחני", "של", "שולחני"]) ∧
    (owner "between the stool and the changer" = "changer" ∧ owner "on the table" ≠ "changer") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CoinsOnTheMoneyChangersTable

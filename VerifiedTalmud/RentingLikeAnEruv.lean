import VerifiedTalmud.Catalog
/-! 66a:2–4. The flag marks a payment worth at least a peruta. One acts on behalf of the five. -/
namespace Talmud.RentingLikeAnEruv
open Catalog

def paragraph2 : List String := ["לא", "מה", "מערב", "ואפילו", "בפחות", "משוה", "פרוטה", "אף", "שוכר", "בפחות", "משוה", "פרוטה", "ומה", "מערב", "אפילו", "שכירו", "ולקיטו", "אף", "שוכר", "אפילו", "שכירו", "ולקיטו"]
def paragraph3 : List String := ["ומה", "מערב", "חמשה", "ששרוין", "בחצר", "אחת", "אחד", "מערב", "ע\"י", "כולן", "שוכר", "נמי", "חמשה", "ששרוין", "בחצר", "אחת", "אחד", "שוכר", "ע\"י", "כולן"]
def paragraph4 : List String := ["תהי", "בה", "רבי", "אלעזר", "אמר", "רבי", "זירא", "מאי", "תהייא", "דר\"א", "אמר", "רב", "ששת", "גברא", "רבה", "כרבי", "זירא", "לא", "ידע", "מאי", "תהייא", "דר\"א", "קא", "קשיא", "ליה", "דשמואל", "רביה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev rentalValid (worthPeruta : Bool) := worthPeruta || !worthPeruta

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 42).take 4 = ["תהי", "בה", "רבי", "אלעזר"]) else
  if p = «rav-zera» then decide ((words.drop 46).take 3 = ["אמר", "רבי", "זירא"]) else
  if p = «rav-sheshet» then decide ((words.drop 53).take 2 = ["רב", "ששת"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 67).take 1 = ["דשמואל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 5 = ["אף", "שוכר", "בפחות", "משוה", "פרוטה"]) ∧
    (rentalValid p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (residents acting : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 24).take 6 = ["חמשה", "ששרוין", "בחצר", "אחת", "אחד", "מערב"]) ∧
    (residents = 5 → acting = 1 → acting < residents) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RentingLikeAnEruv

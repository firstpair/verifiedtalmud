import VerifiedTalmud.Catalog
/-! 39a:5–6. The record gives the teacher he cites. Count the blessing before it, the prayer on leaving his place and the prayer on turning from the congregation. Rav Ḥisda taught the last to Rav Ukva, who is not linked. -/
namespace Talmud.PriestsThreeRecitations
open Catalog

def paragraph5 : List String := ["מאי", "מברך", "אמר", "רבי", "זירא", "אמר", "רב", "חסדא", "אשר", "קדשנו", "בקדושתו", "של", "אהרן", "וצונו", "לברך", "את", "עמו", "ישראל", "באהבה"]
def paragraph6 : List String := ["כי", "עקר", "כרעיה", "מאי", "אמר", "יהי", "רצון", "מלפניך", "ה'", "אלהינו", "שתהא", "ברכה", "זו", "שצויתנו", "לברך", "את", "עמך", "ישראל", "לא", "יהא", "בה", "מכשול", "ועון", "וכי", "מהדר", "אפיה", "מציבורא", "מאי", "אמר", "אדבריה", "רב", "חסדא", "לרב", "עוקבא", "ודרש", "רבונו", "של", "עולם", "עשינו", "מה", "שגזרת", "עלינו", "עשה", "עמנו"]

def words : List String := paragraph5 ++ paragraph6
abbrev blessingFrom (p : Person) : Option Person := if p = «rav-zera» then some «rav-chisda» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 3).take 2 = ["רבי", "זירא"]) else
  if p = «rav-chisda» then decide ((words.drop 6).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 8).take 5 = ["אשר", "קדשנו", "בקדושתו", "של", "אהרן"]) ∧
    (blessingFrom «rav-zera» = some «rav-chisda») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (before walking turning : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 42).take 6 = ["וכי", "מהדר", "אפיה", "מציבורא", "מאי", "אמר"]) ∧
    (before = 1 → walking = 1 → turning = 1 → before + walking + turning = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PriestsThreeRecitations

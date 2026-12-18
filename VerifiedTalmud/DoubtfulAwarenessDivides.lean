import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 18b:12–13. The baraita corresponds to the case where awareness of doubt does not divide the acts. The objection of Rav Idi bar Avin assumes that awareness of doubt divides. Rabbi Zeira’s statement is then assigned to another view. -/
namespace Talmud.DoubtfulAwarenessDivides
open Catalog

def paragraph12 : List String := ["מתיב", "רב", "אידי", "בר", "אבין", "אכל", "ושתה", "בהעלם", "אחת", "אינו", "חייב", "אלא", "חטאת", "אחת", "והא", "בין", "אכילה", "לשתייה", "אי", "אפשר", "דלא", "הוה", "שהות", "ביום", "דמתיידע", "ליה", "וכפר", "ליה", "דיוה\"כ", "במקום", "אשם", "תלוי", "קאי", "וקתני", "אינו", "חייב", "אלא", "חטאת", "אחת"]
def paragraph13 : List String := ["ואי", "סלקא", "דעתך", "ידיעות", "ספק", "מחלקות", "לחטאות", "ליחייב", "שתי", "חטאות", "אמרי", "כי", "אמר", "ר'", "זירא", "לרבי", "הא", "רבנן", "היא"]

def words : List String := paragraph12 ++ paragraph13
abbrev offerings (divides : Bool) : Nat := if divides then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 53).take 1 = ["זירא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-idi-bar-avin-unspecified» then decide ((paragraph12.drop 1).take 4 = ["רב", "אידי", "בר", "אבין"]) else
  false

theorem textualCase  :
    (participant «rav-idi-bar-avin-unspecified» = true) ∧
    ((inPassage «rav-zera» = true ∧
     (words.drop 9).take 5 = ["אינו", "חייב", "אלא", "חטאת", "אחת"]) ∧
    (offerings false = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (participant «rav-idi-bar-avin-unspecified» = true) ∧
    ((inPassage «rav-zera» = true ∧
     (words.drop 46).take 3 = ["ליחייב", "שתי", "חטאות"]) ∧
    (offerings d = 2 ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DoubtfulAwarenessDivides

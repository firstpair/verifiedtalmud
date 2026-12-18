import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 16a:13–14. The first flag marks a city found and listed by those returning from exile, the second the view that the first sanctification held for the future. On this statement it did not, so only the listed cities remain holy. He objects that the Sages’ short list cannot be all the walled cities, since the verse counts sixty in Argov. -/
namespace Talmud.SixtyCitiesOfArgov
open Catalog

def paragraph13 : List String := ["אלא", "הני", "תנאי", "דתניא", "א\"ר", "ישמעאל", "ברבי", "יוסי", "למה", "מנו", "חכמים", "את", "אלו", "שכשעלו", "בני", "הגולה", "מצאו", "אלו", "וקידשום", "אבל", "ראשונות", "בטלו", "משבטלה", "הארץ", "אלמא", "קסבר", "קדושה", "ראשונה", "קידשה", "לשעתה", "ולא", "קידשה", "לעתיד", "לבא"]
def paragraph14 : List String := ["ורמינהי", "אמר", "ר'", "ישמעאל", "בר'", "יוסי", "וכי", "אלו", "בלבד", "היו", "והלא", "כבר", "נאמר", "(דברים", "ג,", "ד)", "ששים", "עיר", "כל", "חבל", "ארגוב", "ממלכת", "עוג", "בבשן", "כל", "אלה", "ערים", "בצורות", "חומה", "גבוהה", "אלא", "למה", "מנו", "חכמים", "את", "אלו", "שכשעלו", "בני", "הגולה", "מצאו", "אלו", "וקידשום"]

def words : List String := paragraph13 ++ paragraph14
abbrev citiesOfArgov : Nat := 60
abbrev stillHoly (foundByReturnees firstSanctityPermanent : Bool) := foundByReturnees || firstSanctityPermanent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 36).take 4 = ["ר'", "ישמעאל", "בר'", "יוסי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «og» then decide ((paragraph14.drop 22).take 1 = ["עוג"]) else
  false

theorem textualCase (r p : Bool) :
    (participant «og» = true) ∧
    ((inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 28).take 6 = ["קידשה", "לשעתה", "ולא", "קידשה", "לעתיד", "לבא"]) ∧
    (stillHoly r false = r ∧ (stillHoly r p = false ↔ (r = false ∧ p = false)))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> decide

theorem consequence (c : Nat) :
    (participant «og» = true) ∧
    ((inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 50).take 5 = ["ששים", "עיר", "כל", "חבל", "ארגוב"]) ∧
    (c = citiesOfArgov → c = 60)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold citiesOfArgov
  omega

end Talmud.SixtyCitiesOfArgov

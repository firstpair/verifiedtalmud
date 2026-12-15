import VerifiedTalmud.Catalog
/-! 3a:11–12. The baraita that supports Rabbi Yoḥanan cites the four hundred and eightieth year after the Exodus: four hundred and eighty. The flags mark that Sihon was killed after Aaron died on the first of Av and that it was before the next Nisan. Then both fall in the fortieth year, which shows that the count of years changes only at Nisan. -/
namespace Talmud.KingsCountedFromNisanAndSihon
open Catalog

def paragraph11 : List String := ["תניא", "כוותיה", "דר'", "יוחנן", "מניין", "שאין", "מונין", "להם", "למלכים", "אלא", "מניסן", "שנא'", "(מלכים", "א", "ו,", "א)", "ויהי", "בשמונים", "שנה", "וארבע", "מאות", "שנה", "לצאת", "בני", "ישראל", "מארץ", "מצרים", "וגו'", "וכתיב", "(במדבר", "לג,", "לח)", "ויעל", "אהרן", "הכהן", "אל", "הר", "ההר", "על", "פי", "ה'", "וגו'", "[וכתיב", "(דברים", "א,", "ג)", "ויהי", "בארבעים", "שנה", "בעשתי", "עשר", "חדש]"]
def paragraph12 : List String := ["וכתיב", "(דברים", "א,", "ד)", "אחרי", "הכותו", "את", "סיחון", "וגו'", "ואומר", "וישמע", "הכנעני", "וגו'", "ואומר", "ויראו", "כל", "העדה", "כי", "גוע", "אהרן", "וגו'", "ואומר", "ויהי", "בחדש", "הראשון", "בשנה", "השנית", "וגו'"]

def words : List String := paragraph11 ++ paragraph12
abbrev yearsFromExodus (hundreds rest : Nat) : Nat := hundreds + rest
abbrev stillFortiethYear (afterAaronsDeath beforeNisan : Bool) : Bool := afterAaronsDeath && beforeNisan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «sichon1» then decide ((words.drop 59).take 1 = ["סיחון"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «sichon1» = true ∧
     (words.drop 16).take 6 = ["ויהי", "בשמונים", "שנה", "וארבע", "מאות", "שנה"]) ∧
    (a = 400 → b = 80 → yearsFromExodus a b = 480) := by
  refine ⟨by decide, ?_⟩
  intro h1 h2
  subst h1
  subst h2
  rfl

theorem consequence (a n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «sichon1» = true ∧
     (words.drop 56).take 4 = ["אחרי", "הכותו", "את", "סיחון"]) ∧
    (stillFortiethYear a n = true ↔ a = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases n <;> decide

end Talmud.KingsCountedFromNisanAndSihon

import VerifiedTalmud.Catalog
/-! 55a:5–8. The flags mark that the offering is of the most sacred order and that it is juxtaposed with the sin offering. The ram is called sacred but not most sacred, so the juxtaposition does not restrict it. n counts the offerings sacrificed before shaving. Rava: shaving after any one of the three suffices after the fact. -/
namespace Talmud.NaziritesRamNotMostSacred
open Catalog

def paragraph5 : List String := ["אמר", "ליה", "אביי", "אי", "הכי", "גבי", "איל", "נזיר", "דכתיב", "(במדבר", "ו,", "יד)", "והקריב", "את", "קרבנו", "לה'", "כבש", "בן", "שנתו", "תמים", "אחד", "לעולה", "וכבשה", "אחת", "בת", "שנתה", "[תמימה]", "לחטאת", "ואיל", "אחד", "[תמים]", "לשלמים", "הכי", "נמי", "נימא", "דהקיש", "הכתוב", "לחטאת", "מה", "חטאת", "אינה", "נאכלת", "אלא", "לזכרי", "כהונה", "אף", "איל", "נזיר", "נמי", "אינו", "נאכל", "אלא", "לזכרי", "כהונה"]
def paragraph6 : List String := ["הכי", "השתא", "התם", "כיון", "דכתיב", "(במדבר", "ו,", "יט)", "ולקח", "הכהן", "את", "הזרוע", "בשלה", "מן", "האיל", "מכלל", "דכוליה", "בעלים", "אכלי", "ליה"]
def paragraph7 : List String := ["זרוע", "בשלה", "מיהא", "לא", "ליתאכיל", "אלא", "לזכרי", "כהונה", "קשיא"]
def paragraph8 : List String := ["ואיבעית", "אימא", "קדשי", "אקרי", "קדשי", "קדשים", "לא", "איקרו", "ואלא", "למאי", "הלכתא", "איתקש", "אמר", "רבא", "שאם", "גלח", "על", "אחד", "משלשתן", "יצא:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev onlyMalePriests (mostSacred juxtaposed : Bool) : Bool := mostSacred && juxtaposed
abbrev offeringsOfNazir : Nat := 3

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 5 = ["אמר", "ליה", "אביי", "אי", "הכי"]) else
  if p = «rava» then decide ((words.drop 95).take 4 = ["אמר", "רבא", "שאם", "גלח"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 45).take 9 = ["אף", "איל", "נזיר", "נמי", "אינו", "נאכל", "אלא", "לזכרי", "כהונה"]) ∧
    (onlyMalePriests false j = false ∧ onlyMalePriests true true = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (n : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 97).take 5 = ["שאם", "גלח", "על", "אחד", "משלשתן"]) ∧
    (1 ≤ n → n ≤ offeringsOfNazir → n ≥ 1 ∧ n < 4) := by
  refine ⟨by decide, ?_⟩
  unfold offeringsOfNazir
  omega

end Talmud.NaziritesRamNotMostSacred

import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 110a:10–13. The first example sends money to Joiarib and the offering to Jedaiah. The flags track payment of principal first and payment of the additional fifth. Only the former controls the order test. The first flag marks a return by day, the second a return of the whole. Since the Torah calls it a guilt offering, returning it at night or in halves does not fulfill the duty. -/
namespace Talmud.PrincipalBeforeTheGuiltOffering
open Catalog

def paragraph10 : List String := ["נתן", "הכסף", "ליהויריב", "ואשם", "לידעיה", "יצא", "אשם", "ליהויריב", "וכסף", "לידעיה", "אם", "קיים", "האשם", "יקריבוהו", "בני", "ידעיה", "ואם", "לא", "יחזיר", "ויביא", "אשם", "אחר", "שהמביא", "גזילו", "עד", "שלא", "הביא", "אשמו", "יצא", "הביא", "אשמו", "עד", "שלא", "הביא", "גזילו", "לא", "יצא"]
def paragraph11 : List String := ["נתן", "את", "הקרן", "ולא", "נתן", "את", "החומש", "אין", "החומש", "מעכב:"]
def paragraph12 : List String := ["גמ׳", "ת\"ר", "אשם", "זה", "קרן", "המושב", "זה", "חומש", "או", "אינו", "אלא", "אשם", "זה", "איל"]
def paragraph13 : List String := ["ולמאי", "נפקא", "מינה", "לאפוקי", "מדרבא", "דאמר", "רבא", "גזל", "הגר", "שהחזירו", "בלילה", "לא", "יצא", "החזירו", "חצאין", "לא", "יצא", "מ\"ט", "אשם", "קרייה", "רחמנא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev fulfilled (principalFirst fifthPaid : Bool) := principalFirst || (principalFirst && fifthPaid)
abbrev validReturn (byDay whole : Bool) := byDay && whole

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 65).take 3 = ["מדרבא", "דאמר", "רבא"]) else
  if p = «yehoyariv» then decide ((words.drop 2).take 1 = ["ליהויריב"]) else
  if p = «watch-of-jedaiah» then decide ((words.drop 4).take 1 = ["לידעיה"]) else
  false

theorem textualCase (f p : Bool) :
    (inPassage «yehoyariv» = true ∧
     inPassage «watch-of-jedaiah» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 7 = ["שהמביא", "גזילו", "עד", "שלא", "הביא", "אשמו", "יצא"]) ∧
    (fulfilled true f = true ∧ fulfilled false f = false ∧ fulfilled p true = fulfilled p false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> decide

theorem consequence (w d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 68).take 10 = ["גזל", "הגר", "שהחזירו", "בלילה", "לא", "יצא", "החזירו", "חצאין", "לא", "יצא"]) ∧
    (validReturn true true = true ∧ validReturn false w = false ∧ validReturn d false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

end Talmud.PrincipalBeforeTheGuiltOffering

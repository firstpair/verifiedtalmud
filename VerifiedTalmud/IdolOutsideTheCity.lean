import VerifiedTalmud.Catalog
/-! 11b:11–12. The flag records that the idolatry is in the place asked about. A true flag denotes the version in which the example is stated in Rabbi Ḥanina’s name and a false flag the version in which it is asked of him. Both name it, so the result ignores the flag. The other sage is abbreviated and not modeled. -/
namespace Talmud.IdolOutsideTheCity
open Catalog

def paragraph11 : List String := ["מתני׳", "עיר", "שיש", "בה", "עבודת", "כוכבים", "חוצה", "לה", "מותר", "היה", "חוצה", "לה", "עבודת", "כוכבים", "תוכה", "לה", "מותר", "מהו", "לילך", "לשם", "בזמן", "שהדרך", "מיוחדת", "לאותו", "מקום", "אסור", "ואם", "היה", "יכול", "להלך", "בה", "למקום", "אחר", "מותר:"]
def paragraph12 : List String := ["גמ׳", "ה\"ד", "חוצה", "לה", "אמר", "רשב\"ל", "משום", "ר'", "חנינא", "כגון", "עטלוזא", "של", "עזה", "וא\"ד", "בעא", "מיניה", "רשב\"ל", "מר\"ח", "עטלוזא", "של", "עזה", "מהו", "א\"ל", "לא", "הלכת", "לצור", "מימיך", "וראית", "ישראל", "ועובד", "כוכבים"]

def words : List String := paragraph11 ++ paragraph12
abbrev permittedPlace (idolHere : Bool) := !idolHere
abbrev exampleNamed (_askedVersion : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 42).take 1 = ["חנינא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 1).take 8 = ["עיר", "שיש", "בה", "עבודת", "כוכבים", "חוצה", "לה", "מותר"] ∧
     (words.drop 9).take 8 = ["היה", "חוצה", "לה", "עבודת", "כוכבים", "תוכה", "לה", "מותר"]) ∧
    (permittedPlace i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 44).take 3 = ["עטלוזא", "של", "עזה"]) ∧
    (exampleNamed a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.IdolOutsideTheCity

import VerifiedTalmud.Catalog
/-! 168b:1–2. The first flag marks naming the original witnesses, the second the court’s signature. The ratification is valid when it names them and the court signs. “We were sitting as three”: a court of three. -/
namespace Talmud.RatifyingAnErasedDocument
open Catalog

def paragraph1 : List String := ["ופלוני", "ופלוני", "עדיו:"]
def paragraph2 : List String := ["גמ׳", "ת\"ר", "איזהו", "קיומו", "במותב", "תלתא", "הוינא", "אנו", "פלוני", "ופלוני", "ופלוני", "הוציא", "פלוני", "בן", "פלוני", "שטר", "מחוק", "לפנינו", "ביום", "פלוני", "ופלוני", "ופלוני", "עדיו", "ואם", "כתוב", "בו", "הוזקקנו", "לעדותן", "של", "עדים", "ונמצאת", "עדותן", "מכוונת", "גובה", "ואינו", "צריך", "להביא", "ראיה", "ואם", "לאו", "צריך", "להביא", "ראיה"]

def words : List String := paragraph1 ++ paragraph2
abbrev courtSize : Nat := 3
abbrev ratified (witnessesNamed courtSigned : Bool) : Bool := witnessesNamed && courtSigned

theorem textualCase (c : Bool) :
    ((words.drop 23).take 3 = ["ופלוני", "ופלוני", "עדיו"]) ∧
    (ratified true c = c ∧ ratified false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (n : Nat) :
    ((words.drop 7).take 3 = ["במותב", "תלתא", "הוינא"]) ∧
    (n = courtSize → n = 3) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  rfl

end Talmud.RatifyingAnErasedDocument

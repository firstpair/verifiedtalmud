import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 6a:8–11. The congregation of “God stands in the congregation of God” is ten, the judges of the same verse are three. Any group large enough to pray as a congregation is large enough to be a court. From “Then they that feared the Lord spoke one with the other”, two who study suffice. A court of three therefore always includes such a pair. -/
namespace Talmud.DivinePresenceWithTenThreeAndTwo
open Catalog

def paragraph8 : List String := ["אמר", "רבין", "בר", "רב", "אדא", "א\"ר", "יצחק", "מנין", "שהקב\"ה", "מצוי", "בבית", "הכנסת", "שנאמר", "(תהלים", "פב,", "א)", "אלהים", "נצב", "בעדת", "אל"]
def paragraph9 : List String := ["ומנין", "לעשרה", "שמתפללין", "ששכינה", "עמהם", "שנאמר", "אלהים", "נצב", "בעדת", "אל"]
def paragraph10 : List String := ["ומנין", "לשלשה", "שיושבין", "בדין", "ששכינה", "עמהם", "שנאמר", "(תהלים", "פב,", "א)", "בקרב", "אלהים", "ישפוט"]
def paragraph11 : List String := ["ומנין", "לשנים", "שיושבים", "ועוסקין", "בתורה", "ששכינה", "עמהם", "שנאמר", "(מלאכי", "ג,", "טז)", "אז", "נדברו", "יראי", "ה'", "איש", "אל", "רעהו", "ויקשב", "ה'", "וגו'"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev prayerQuorum : Nat := 10
abbrev courtSize : Nat := 3
abbrev studyPair : Nat := 2

def inPassage (p : Person) : Bool :=
  if p = «ravin-b-rav-adda» then decide ((words.drop 0).take 5 = ["אמר", "רבין", "בר", "רב", "אדא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((paragraph8.drop 5).take 2 = ["א\"ר", "יצחק"]) else
  if p = «malachi» then decide ((paragraph11.drop 8).take 1 = ["(מלאכי"]) else
  false

theorem textualCase (n : Nat) :
    (participant «rabbi-yitzhak» = true ∧
     participant «malachi» = true) ∧
    ((inPassage «ravin-b-rav-adda» = true ∧
     (words.drop 20).take 3 = ["ומנין", "לעשרה", "שמתפללין"]) ∧
    (n ≥ prayerQuorum → n ≥ courtSize ∧ prayerQuorum - courtSize = 7)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold prayerQuorum courtSize
  omega

theorem consequence (n : Nat) :
    (participant «rabbi-yitzhak» = true ∧
     participant «malachi» = true) ∧
    ((inPassage «ravin-b-rav-adda» = true ∧
     (words.drop 43).take 5 = ["ומנין", "לשנים", "שיושבים", "ועוסקין", "בתורה"]) ∧
    (n ≥ courtSize → n ≥ studyPair ∧ courtSize = studyPair + 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold courtSize studyPair
  omega

end Talmud.DivinePresenceWithTenThreeAndTwo

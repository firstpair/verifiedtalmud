import VerifiedTalmud.Catalog
/-! 6b:2–3. Separate the inquiry about a regular worshipper from the favorable interpretation of an absence. A change of purpose affects the latter branch exactly for a regular attendee who is absent. Two absent regular attendees may prompt the same inquiry and receive opposite interpretations. No rule from the fact of inquiry alone recovers this distinction. -/
namespace Talmud.RavinAndTheMissingWorshipper
open Catalog

def paragraph2 : List String := ["אמר", "רבין", "בר", "רב", "אדא", "אמר", "רבי", "יצחק", "כל", "הרגיל", "לבא", "לבית", "הכנסת", "ולא", "בא", "יום", "אחד", "הקב\"ה", "משאיל", "בו", "שנאמר", "(ישעיהו", "נ,", "י)", "מי", "בכם", "ירא", "ה'", "שומע", "בקול", "עבדו", "אשר", "הלך", "חשכים", "ואין", "נוגה", "לו"]
def paragraph3 : List String := ["אם", "לדבר", "מצוה", "הלך", "נוגה", "לו", "ואם", "לדבר", "הרשות", "הלך", "אין", "נוגה", "לו"]

def words : List String := paragraph2 ++ paragraph3
def inquiry (regular absent : Bool) := regular && absent
def favorable (regular absent duty : Bool) := inquiry regular absent && duty

def inPassage (p : Person) : Bool :=
  if p = «ravin-b-rav-adda» then decide ((words.drop 1).take 4 = ["רבין", "בר", "רב", "אדא"]) else
  false

theorem textualCase (r a : Bool) :
    (inPassage «ravin-b-rav-adda» = true ∧
     (words.drop 8).take 9 = ["כל", "הרגיל", "לבא", "לבית", "הכנסת", "ולא", "בא", "יום", "אחד"] ∧
     (words.drop 37).take 6 = ["אם", "לדבר", "מצוה", "הלך", "נוגה", "לו"] ∧
     (words.drop 43).take 7 = ["ואם", "לדבר", "הרשות", "הלך", "אין", "נוגה", "לו"]) ∧
    (favorable r a true ≠ favorable r a false ↔ inquiry r a = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

theorem consequence  :
    (inPassage «ravin-b-rav-adda» = true ∧
     (words.drop 17).take 3 = ["הקב\"ה", "משאיל", "בו"] ∧
     (words.drop 37).take 4 = ["אם", "לדבר", "מצוה", "הלך"] ∧
     (words.drop 43).take 4 = ["ואם", "לדבר", "הרשות", "הלך"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ d, f (inquiry true true) = favorable true true d) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h true).symm.trans (h false); contradiction

end Talmud.RavinAndTheMissingWorshipper

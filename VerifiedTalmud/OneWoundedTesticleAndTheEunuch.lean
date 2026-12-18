import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 75a:17–18. The number counts wounded testicles; the flag marks a man who was born with only one. Even a single wounded testicle disqualifies him. A man who has only one testicle resembles a eunuch by natural causes and is fit to marry into the congregation, whatever the count of wounds the model would otherwise apply. -/
namespace Talmud.OneWoundedTesticleAndTheEunuch
open Catalog

def paragraph17 : List String := ["איזהו", "פצוע:", "תנו", "רבנן", "איזהו", "פצוע", "דכא", "כל", "שנפצעו", "ביצים", "שלו", "ואפילו", "אחת", "מהן", "ואפי'", "ניקבו", "ואפילו", "נמוקו", "ואפילו", "חסרו", "אמר", "רבי", "ישמעאל", "בנו", "של", "ר'", "יוחנן", "בן", "ברוקה", "שמעתי", "מפי", "חכמים", "בכרם", "ביבנה", "כל", "שאין", "לו", "אלא", "ביצה", "אחת", "אינו", "אלא", "סריס", "חמה", "וכשר"]
def paragraph18 : List String := ["סריס", "חמה", "ס\"ד", "אלא", "הרי", "הוא", "כסריס", "חמה", "וכשר"]

def words : List String := paragraph17 ++ paragraph18
abbrev disqualified (wounded : Nat) (bornWithOne : Bool) : Bool := !bornWithOne && decide (wounded ≥ 1)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 22).take 7 = ["ישמעאל", "בנו", "של", "ר'", "יוחנן", "בן", "ברוקה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-berokah» then decide ((paragraph17.drop 25).take 4 = ["ר'", "יוחנן", "בן", "ברוקה"]) else
  false

theorem textualCase  :
    (participant «rabbi-yohanan-b-berokah» = true) ∧
    ((inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 11).take 3 = ["ואפילו", "אחת", "מהן"]) ∧
    (disqualified 1 false = true ∧ disqualified 2 false = true ∧ disqualified 0 false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Nat) :
    (participant «rabbi-yohanan-b-berokah» = true) ∧
    ((inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 48).take 6 = ["אלא", "הרי", "הוא", "כסריס", "חמה", "וכשר"]) ∧
    (disqualified w true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [disqualified]

end Talmud.OneWoundedTesticleAndTheEunuch

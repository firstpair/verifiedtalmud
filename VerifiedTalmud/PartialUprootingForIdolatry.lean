import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 90a:3–4. One positive and one negative commandment. The flags mark idolatry and uprooting a commandment entirely. -/
namespace Talmud.PartialUprootingForIdolatry
open Catalog

def paragraph3 : List String := ["מתיב", "רב", "המנונא", "(דברים", "יג,", "ו)", "ללכת", "זו", "מצות", "עשה", "בה", "זו", "מצות", "לא", "תעשה", "ואי", "סלקא", "דעתך", "בעבודת", "כוכבים", "עשה", "בעבודת", "כוכבים", "היכי", "משכחת", "לה", "תרגמה", "רב", "חסדא", "(דברים", "יב,", "ג)", "ונתצתם"]
def paragraph4 : List String := ["רב", "המנונא", "אמר", "מחלוקת", "בעוקר", "הגוף", "בין", "בעבודת", "כוכבים", "בין", "בשאר", "מצות", "וקיום", "מקצת", "וביטול", "מקצת", "דעבודת", "כוכבים", "דרחמנא", "אמר", "מן", "הדרך", "אפילו", "מקצת", "הדרך"]

def words : List String := paragraph3 ++ paragraph4
abbrev liable (idolatry uprootAll : Bool) := idolatry || uprootAll

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 27).take 2 = ["רב", "חסדא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-hamnuna-unspecified-bavli» then decide ((paragraph3.drop 1).take 2 = ["רב", "המנונא"]) else
  false

theorem textualCase (a b : Nat) :
    (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     (words.drop 6).take 9 = ["ללכת", "זו", "מצות", "עשה", "בה", "זו", "מצות", "לא", "תעשה"]) ∧
    (a = 1 → b = 1 → a + b = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (u : Bool) :
    (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     (words.drop 53).take 5 = ["מן", "הדרך", "אפילו", "מקצת", "הדרך"]) ∧
    (liable true u = true ∧ (liable false u = true ↔ u = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.PartialUprootingForIdolatry

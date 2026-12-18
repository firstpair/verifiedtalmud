import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AlignedBirthCriteria
open Catalog
set_option autoImplicit false

def headFirst (p : Person) (h m t : Nat) := p=«rava» ∧ (h≤t ∧ t<m)

def attribution9 : List String := ["רב", "הונא", "בר", "תחליפא", "משמיה", "דרבא", "אמר", "אפילו", "תימא", "מצומצמין", "ואיפוך", "שמעתתא", "גבי", "בכורות", "שיצאו", "דרך", "מרגלותיהם", "ולד", "דאית", "ביה", "חיותא", "סריך", "ולא", "נפיק", "סנדל", "דלית", "ביה", "חיותא", "שריק", "ונפיק", "גבי", "כריתות", "שיצאו", "דרך", "ראשיהן", "ולד", "דאית", "ביה", "חיותא", "מדנפיק", "רישיה", "הויא", "לידה", "סנדל", "עד", "דנפיק", "רוביה"]

def participant (p : Person) : Bool :=
  if p = «rav-huna-b-tahlifa» then decide ((attribution9.drop 0).take 4 = ["רב", "הונא", "בר", "תחליפא"]) else
  false

theorem gap (h m t : Nat) (x : headFirst «rava» h m t) : (participant «rav-huna-b-tahlifa» = true) ∧
    (h<m ∧ headFirst «rava» h m h) := by
  refine ⟨by decide, ?_⟩
  unfold headFirst at *
  grind

theorem length (h m t : Nat) (x : headFirst «rava» h m t) (k : m=h+1) : (participant «rav-huna-b-tahlifa» = true) ∧
    (t=h ∧ ¬headFirst «rava» h m (t+1)) := by
  refine ⟨by decide, ?_⟩
  unfold headFirst at *
  grind

end Talmud.AlignedBirthCriteria

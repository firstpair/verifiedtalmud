import VerifiedTalmud.Catalog
/-! 87b:3–4. The first flag marks an adult child, the second a child supported at the father’s table. Grown children of others are paid at once. The flags are as before. Where the children are supported at his table he is exempt; where they are not, he pays. -/
namespace Talmud.InjuringOnesOwnGrownChildren
open Catalog

def paragraph3 : List String := ["ובבנו", "גדול", "יתן", "לו", "מיד", "ורמינהו", "החובל", "בבניו", "ובבנותיו", "של", "אחרים", "גדולים", "יתן", "להם", "מיד", "קטנים", "יעשה", "להם", "סגולה", "בבניו", "ובבנותיו", "שלו", "פטור"]
def paragraph4 : List String := ["אמרי", "לא", "קשיא", "כאן", "כשסמוכים", "על", "שלחנו", "כאן", "כשאין", "סמוכין", "על", "שלחנו"]

def words : List String := paragraph3 ++ paragraph4
abbrev paysAtOnce (adult supportedByFather : Bool) : Bool := adult && !supportedByFather

theorem textualCase  :
    ((words.drop 7).take 8 = ["בבניו", "ובבנותיו", "של", "אחרים", "גדולים", "יתן", "להם", "מיד"]) ∧
    (paysAtOnce true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 26).take 4 = ["כאן", "כשסמוכים", "על", "שלחנו"]) ∧
    (paysAtOnce a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.InjuringOnesOwnGrownChildren

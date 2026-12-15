import VerifiedTalmud.Catalog
/-! 94a:1–3. First flag: the later creditor has collected; second: the view of ben Nanas. For the first tanna what he collected can be taken back for the earlier creditor. First flag: the view of ben Nanas; second: one of the fields turns out not to be the husband’s. Since for ben Nanas what is collected stays collected, the fourth wife must swear before she collects; for the first tanna she need not. -/
namespace Talmud.CreditorWhoCollectedFirst
open Catalog

def paragraph1 : List String := ["כגון", "שנמצאת", "אחת", "מהן", "שדה", "שאינה", "שלו", "ובבעל", "חוב", "מאוחר", "שקדם", "וגבה", "קמיפלגי"]
def paragraph2 : List String := ["ת\"ק", "סבר", "מה", "שגבה", "לא", "גבה"]
def paragraph3 : List String := ["ובן", "ננס", "סבר", "מה", "שגבה", "גבה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev keeps (collected benNanasView : Bool) : Bool := collected && benNanasView
abbrev fourthSwears (benNanasView fieldNotHis : Bool) : Bool := benNanasView && fieldNotHis

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-nannas» then decide ((words.drop 20).take 1 = ["ננס"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-shimon-b-nannas» = true ∧
     (words.drop 15).take 4 = ["מה", "שגבה", "לא", "גבה"]) ∧
    (keeps true false = false ∧ keeps false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-shimon-b-nannas» = true ∧
     (words.drop 19).take 6 = ["ובן", "ננס", "סבר", "מה", "שגבה", "גבה"]) ∧
    (keeps true true = true ∧ fourthSwears true true = true ∧ fourthSwears false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.CreditorWhoCollectedFirst

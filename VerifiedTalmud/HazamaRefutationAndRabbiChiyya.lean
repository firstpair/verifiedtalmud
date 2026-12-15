import VerifiedTalmud.Catalog
/-! 4a:9–10. The first flag says witnesses differ from the other sources in being subject to conspiring-witness law, the second that Rabbi Ḥiyya accepts such a refutation. The proposed refutation needs both. Rabbi Ḥiyya does not refute an inference from the law of conspiring witnesses, so his argument stands. -/
namespace Talmud.HazamaRefutationAndRabbiChiyya
open Catalog

def paragraph9 : List String := ["אלא", "פריך", "הכי", "מה", "להצד", "השוה", "שבהן", "שכן", "אינן", "בתורת", "הזמה", "תאמר", "בעדים", "שישנן", "בתורת", "הזמה"]
def paragraph10 : List String := ["הא", "לא", "קשיא", "רבי", "חייא", "תורת", "הזמה", "לא", "פריך"]

def words : List String := paragraph9 ++ paragraph10
abbrev refutes (hazamaDifference chiyyaAcceptsIt : Bool) : Bool := hazamaDifference && chiyyaAcceptsIt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 19).take 4 = ["רבי", "חייא", "תורת", "הזמה"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 7).take 4 = ["שכן", "אינן", "בתורת", "הזמה"]) ∧
    (refutes true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 19).take 6 = ["רבי", "חייא", "תורת", "הזמה", "לא", "פריך"]) ∧
    (refutes h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HazamaRefutationAndRabbiChiyya

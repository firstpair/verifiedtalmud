import VerifiedTalmud.Catalog
/-! 81a:7–10. The first flag says the loaf is missing a ḥalla portion, the second that the portion is a baker’s. The two sources are reconciled: a baker’s ḥalla is small, so the loaf is still valid; a householder’s is not. Rabbi Yoḥanan ben Shaul, who permits the loaf, has no catalog entry. A householder separates one twenty-fourth, a baker selling in the market one forty-eighth. The model checks that a dough yields twice as much ḥalla at the householder’s rate, and that for a dough of n parts the baker’s share never exceeds the householder’s. -/
namespace Talmud.BakersHallaAndTheEruvLoaf
open Catalog

def paragraph7 : List String := ["א\"ר", "יוחנן", "בן", "שאול", "ניטלה", "הימנה", "כדי", "חלתה", "וכדי", "דימועה", "מערבין", "לו", "בה"]
def paragraph8 : List String := ["והתניא", "כדי", "דימועה", "מערבין", "לו", "בה", "כדי", "חלתה", "אין", "מערבין", "לו", "בה"]
def paragraph9 : List String := ["לא", "קשיא", "הא", "בחלת", "נחתום", "הא", "בחלת", "בעל", "הבית"]
def paragraph10 : List String := ["דתנן", "שיעור", "חלה", "אחד", "מעשרים", "וארבעה", "העושה", "עיסה", "לעצמו", "ועיסה", "למשתה", "בנו", "אחד", "מעשרים", "וארבעה", "נחתום", "שהוא", "עושה", "למכור", "בשוק", "וכן", "האשה", "שעשתה", "למכור", "בשוק", "אחד", "מארבעים", "ושמונה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev householderPart : Nat := 24
abbrev bakerPart : Nat := 48
abbrev eruvLoafValid (missingHalla bakersHalla : Bool) := !missingHalla || bakersHalla

theorem textualCase (m b : Bool) :
    ((words.drop 14).take 11 = ["כדי", "דימועה", "מערבין", "לו", "בה", "כדי", "חלתה", "אין", "מערבין", "לו", "בה"]) ∧
    (eruvLoafValid m b = false ↔ m = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

theorem consequence (n : Nat) :
    ((words.drop 49).take 13 = ["נחתום", "שהוא", "עושה", "למכור", "בשוק", "וכן", "האשה", "שעשתה", "למכור", "בשוק", "אחד", "מארבעים", "ושמונה"]) ∧
    (bakerPart = 2 * householderPart ∧ n / bakerPart ≤ n / householderPart) := by
  refine ⟨by decide, ?_⟩
  unfold bakerPart householderPart
  omega

end Talmud.BakersHallaAndTheEruvLoaf

import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8b:8. Aha of Difti asks Ravina about Shmuel’s bowl teaching at 8b:5–6. Follow those Hebrew names despite the final English gloss mentioning Rav. Model relative moisture by an ordered scale, with the threshold itself on the wet side. The second answer changes the comparison to blood. Look for any intermediate moisture score. No physical measurement is asserted. -/
namespace Talmud.DryRelativeToBlood
open Catalog

def words : List String := ["ואיבעית", "אימא", "מנחה", "לגבי", "דם", "כיבש", "דמיא"]

def context8bp5 : List String := ["ואמר", "שמואל", "ל\"ש", "אלא", "מדות", "אבל", "מזרקות", "(של", "דם)", "מקדשות", "את", "היבש", "שנא'", "(במדבר", "ז,", "יג)", "שניהם", "מלאים", "סלת", "בלולה", "בשמן", "למנחה"]
def context8bp6 : List String := ["א\"ל", "רב", "אחא", "מדפתי", "לרבינא", "מנחה", "לחה", "היא", "א\"ל", "לא", "נצרכא", "אלא", "ליבש", "שבה", "(דהיינו", "לבונה"]
abbrev dry1885 (sample standard : Nat) := sample < standard
def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context8bp5.drop 1).take 1 = ["שמואל"]) else
  if p = «rav-aha-of-difti» then decide ((context8bp6.drop 1).take 3 = ["רב", "אחא", "מדפתי"]) else
  if p = «ravina-(i)» then decide ((context8bp6.drop 4).take 1 = ["לרבינא"]) else
  false

theorem textualCase (m a b : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 2).take 5 = ["מנחה", "לגבי", "דם", "כיבש", "דמיא"]) ∧
    ((¬ dry1885 m a ∧ dry1885 m b) ↔ a ≤ m ∧ m < b) := by
  refine ⟨by decide, ?_⟩
  unfold dry1885
  omega

theorem consequence (a b : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 0).take 7 = ["ואיבעית", "אימא", "מנחה", "לגבי", "דם", "כיבש", "דמיא"]) ∧
    ((∃ m, ¬ dry1885 m a ∧ dry1885 m b) ↔ a < b) := by
  refine ⟨by decide, ?_⟩
  unfold dry1885
  constructor
  · rintro ⟨m,h,k⟩
    omega
  · intro h
    exact ⟨a,by omega,h⟩

end Talmud.DryRelativeToBlood

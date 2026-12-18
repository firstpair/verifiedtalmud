import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 31a:3. The preceding narrative at Chullin 30b:16 names Yona bar Tahlifa. Represent parcels by numbers. Any subregion inherits the designation. The wording covers the whole valley. Test each singleton parcel in the valley without assuming a finite enumeration. -/
namespace Talmud.DesignationOfTheWholeValley
open Catalog

def words : List String := ["דמזמין", "ליה", "לעפר", "דכולה", "פתקא:"]

def context30bp16 : List String := ["רבא", "הוה", "בדיק", "ליה", "גירא", "לר'", "יונה", "בר", "תחליפא", "ושחט", "בה", "עופא", "בהדי", "דפרח", "ודלמא", "עביד", "חלדה", "חזינן"]
abbrev covers1915 (valley designated : Nat → Prop) := ∀ n, valley n → designated n
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yona-b-tahlifa» then decide ((context30bp16.drop 6).take 3 = ["יונה", "בר", "תחליפא"]) else
  false

theorem textualCase (v d s : Nat → Prop) :
    (inPassage «rabbi-yona-b-tahlifa» = true ∧
     (words.drop 0).take 5 = ["דמזמין", "ליה", "לעפר", "דכולה", "פתקא:"]) ∧
    (covers1915 v d → (∀ n, s n → v n) → covers1915 s d) := by
  refine ⟨by decide, ?_⟩
  intro h hsub n hn
  exact h n (hsub n hn)

theorem consequence (v d : Nat → Prop) :
    (inPassage «rabbi-yona-b-tahlifa» = true ∧
     (words.drop 2).take 3 = ["לעפר", "דכולה", "פתקא:"]) ∧
    (covers1915 v d ↔ ∀ x, v x → covers1915 (fun n => n = x) d) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h x hx n hn
    subst n
    exact h x hx
  · intro h n hn
    exact h n hn n rfl

end Talmud.DesignationOfTheWholeValley

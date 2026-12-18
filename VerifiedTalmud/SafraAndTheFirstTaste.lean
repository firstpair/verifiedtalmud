import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 47a:4. In Rav’s report, once a guest’s first act is outside the period before the leader tastes, any subsequent act also falls outside that period. Model tasting as no later than eating. Rav Safra’s wording catches an act missed by an eating-only test precisely if the leader tastes between the two events, including the later endpoint. -/
namespace Talmud.SafraAndTheFirstTaste
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "בריה", "דרב", "שמואל", "בר", "שילת", "משמיה", "דרב", "אין", "המסובין", "רשאין", "לאכול", "כלום", "עד", "שיטעום", "הבוצע", "יתיב", "רב", "ספרא", "וקאמר", "לטעום", "איתמר"]

def before (leader : Nat) (time : Nat) := time < leader

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 1 = ["דרב"]) else
  if p = «rav-safra» then decide ((words.drop 19).take 2 = ["רב", "ספרא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-rav-shmuel-b-shilat» then decide ((words.drop 1).take 7 = ["רב", "יהודה", "בריה", "דרב", "שמואל", "בר", "שילת"]) else
  false

theorem textualCase (l t u : Nat) :
    (participant «rav-yehudah-b-rav-shmuel-b-shilat» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 10).take 8 = ["אין", "המסובין", "רשאין", "לאכול", "כלום", "עד", "שיטעום", "הבוצע"]) ∧
    (¬ before l t → t ≤ u → ¬ before l u)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold before
  omega

theorem consequence (t e l : Nat) :
    (participant «rav-yehudah-b-rav-shmuel-b-shilat» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 19).take 5 = ["רב", "ספרא", "וקאמר", "לטעום", "איתמר"]) ∧
    (t ≤ e → ((before l t ∧ ¬ before l e) ↔ t < l ∧ l ≤ e))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold before
  omega

end Talmud.SafraAndTheFirstTaste

import VerifiedTalmud.Catalog
/-! 47a:2–3. The number is a quarter of the damage. Where it is uncertain whether the calf was with the cow when it gored, a quarter of the damage is paid from the offspring; where it is certain, the full half-damage. The flags mark that the young is part of the damager’s body and that it is mere excretion. The calf is the cow’s own body; an egg is mere excretion. -/
namespace Talmud.CowsOffspringHensEggs
open Catalog

def paragraph2 : List String := ["טעמא", "דלא", "ידעינן", "אי", "הוה", "ולד", "בהדה", "כי", "נגחה", "אי", "לא", "הוה", "אבל", "אי", "פשיטא", "לן", "דהוה", "ולד", "בהדה", "כי", "נגחה", "משתלם", "כוליה", "חצי", "נזק", "מולד"]
def paragraph3 : List String := ["רבא", "לטעמיה", "דאמר", "רבא", "פרה", "שהזיקה", "גובה", "מולדה", "מאי", "טעמא", "גופה", "היא", "תרנגולת", "שהזיקה", "אינו", "גובה", "מביצתה", "מ\"ט", "פירשא", "בעלמא", "הוא"]

def words : List String := paragraph2 ++ paragraph3
abbrev fromOffspring (certainWithCalf : Bool) (damage : Nat) : Nat := if certainWithCalf then damage / 2 else damage / 4
abbrev collects (partOfBody mereExcretion : Bool) : Bool := partOfBody && !mereExcretion

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 28).take 2 = ["דאמר", "רבא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 21).take 5 = ["משתלם", "כוליה", "חצי", "נזק", "מולד"]) ∧
    (fromOffspring true (4 * n) = 2 * n ∧ fromOffspring false (4 * n) = n) := by
  refine ⟨by decide, ?_⟩
  constructor <;> simp [fromOffspring] <;> omega

theorem consequence (b e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 38).take 5 = ["תרנגולת", "שהזיקה", "אינו", "גובה", "מביצתה"]) ∧
    (collects b e = true ↔ b = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

end Talmud.CowsOffspringHensEggs

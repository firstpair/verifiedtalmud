import VerifiedTalmud.Catalog
/-! 76b:12–13. Count one for each message sent from there. The flag marks what is part of the animal’s own body, such as the dangling limb, as against the fetus. -/
namespace Talmud.ThreeMessagesOnLimb
open Catalog

def paragraph12 : List String := ["שלחו", "מתם", "הלכתא", "כוותיה", "דרב", "הדור", "שלחו", "כוותיה", "דשמואל", "הדור", "שלחו", "כוותיה", "דרב", "ואבר", "עצמו", "מטמא", "במשא"]
def paragraph13 : List String := ["מתיב", "רב", "חסדא", "לא", "אם", "טיהרה", "שחיטת", "טרפה", "אותה", "ואת", "האבר", "המדולדל", "בה", "דבר", "שגופה", "תטהר", "את", "העובר", "דבר", "שאינו", "גופה"]

def words : List String := paragraph12 ++ paragraph13
abbrev purified (partOfBody : Bool) := partOfBody

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 2 = ["כוותיה", "דרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 1 = ["דשמואל"]) else
  if p = «rav-chisda» then decide ((words.drop 19).take 1 = ["חסדא"]) else
  false

theorem textualCase (r s : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 5).take 8 = ["הדור", "שלחו", "כוותיה", "דשמואל", "הדור", "שלחו", "כוותיה", "דרב"]) ∧
    (r = 2 → s = 1 → r + s = 3 ∧ s < r) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 30).take 2 = ["דבר", "שגופה"] ∧
     (words.drop 35).take 3 = ["דבר", "שאינו", "גופה"]) ∧
    (purified a ≠ purified b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ThreeMessagesOnLimb

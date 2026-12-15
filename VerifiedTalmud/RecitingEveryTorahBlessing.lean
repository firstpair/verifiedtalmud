import VerifiedTalmud.Catalog
/-! 11b:18–19. Rav Hamnuna (left unnamed, per the convention for his catalog entries) calls his formula the finest; the number counts the formulas proposed, and the flag says all are said. Therefore let us say them all: each formula has its own merit. -/
namespace Talmud.RecitingEveryTorahBlessing
open Catalog

def paragraph18 : List String := ["ורב", "המנונא", "אמר", "אשר", "בחר", "בנו", "מכל", "העמים", "ונתן", "לנו", "את", "תורתו", "ברוך", "אתה", "ה'", "נותן", "התורה", "אמר", "רב", "המנונא", "זו", "היא", "מעולה", "שבברכות"]
def paragraph19 : List String := ["הלכך", "לימרינהו", "לכולהו:"]

def words : List String := paragraph18 ++ paragraph19
abbrev blessingsSaid (all : Bool) (n : Nat) : Nat := if all then n else 1

theorem textualCase  :
    ((words.drop 20).take 4 = ["זו", "היא", "מעולה", "שבברכות"]) ∧
    (blessingsSaid false 3 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 2 = ["הלכך", "לימרינהו"]) ∧
    (blessingsSaid true 3 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RecitingEveryTorahBlessing

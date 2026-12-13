import VerifiedTalmud.Catalog
/-! 3:9:2. TEXT Compare the pointed name with the two words at the head of the citation, ignoring the final stop only. Distinguish verbal evidence from a judgment of character. -/
namespace Talmud.KidorDivision
open Catalog

def reading : List String := ["מִיכָּן", "הָיָה", "רִבִּי", "מֵאִיר", "דּוֹרֵשׁ", "שֵׁמוֹת.", "חַד", "בַּר", "נַשׁ", "הֲוָה", "שְׁמֵיהּ", "כִּידוֹר.", "אֲמַר", "לוֹן", "רִבִּי", "מֵאִיר.", "הוֹבֵּא", "לְכוֹן", "מִינֵּיהּ.", "בַּר", "נַשׁ", "בִּישׁ", "הוּא.", "כִּי", "דוֹר", "תַּהְפּוּכוֹת", "הֵמָּה."]

def stripStop (s : String) := s.toList.filter (· != '.')
def evidence (p : Person) (n : Nat) :=
  p = «rabbi-meir» ∧ stripStop (reading[11]!) =
    ((reading.drop 23).take n).flatMap String.toList

theorem matchPair : evidence «rabbi-meir» 2 := by
  constructor
  · rfl
  · decide

theorem recover (p : Person) (n : Nat) : evidence p n ↔ p = «rabbi-meir» ∧ n = 2 := by
  have h : ∀ k, stripStop (reading[11]!) ≠
      ((reading.drop 23).take (k+4)).flatMap String.toList := by
    intro k
    rw [List.take_of_length_le (by have : (reading.drop 23).length = 4 := (by decide); omega)]
    decide
  match n with
  | 2 => exact ⟨fun r => ⟨r.1,rfl⟩,fun r => ⟨r.1,matchPair.2⟩⟩
  | 0 | 1 | 3 => unfold evidence; constructor <;> intro q <;> rcases q with ⟨a,b⟩ <;> exfalso <;> revert b <;> decide
  | k+4 => exact ⟨fun r => False.elim (h k r.2),fun r => by have := r.2; omega⟩

inductive Command where
  | ark | trumpets | knives | serpent
  deriving DecidableEq

def material : Command → Option String
  | .ark => some "גופר"
  | .trumpets => some "כסף"
  | .knives => some "צורים"
  | .serpent => none

def supplied (p : Person) (c : Command) : Option String :=
  if p = «moses» ∧ c = .serpent then some "נחושת" else material c

theorem changed (p : Person) (c : Command) :
    supplied p c ≠ material c ↔ p = «moses» ∧ c = .serpent := by
  by_cases hp : p = «moses» <;> cases c <;> simp [supplied,material,hp]

end Talmud.KidorDivision

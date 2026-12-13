import VerifiedTalmud.Catalog

namespace Talmud.OneLetterAbbreviation
open Catalog

/- SOURCE: Shabbat 104b:1–2.
MODELING: For durable writing in one lapse compare an ordinary minimum of two letters with Rabbi Yehoshua ben Beteira's stated exception for one shorthand character. Exclude other defects. -/

def ordinary (letters : Nat) := 2≤letters

def exception (p : Person) (letters : Nat) (abbreviation : Prop) := p=«rabbi-yehoshua-ben-beteira» ∧ (2≤letters ∨ (letters=1 ∧ abbreviation))

theorem singleCharacter (letters : Nat) (abbreviation : Prop) : exception «rabbi-yehoshua-ben-beteira» letters abbreviation ∧ ¬ordinary letters ↔ letters=1 ∧ abbreviation := by
  unfold ordinary exception at *
  grind

theorem effectOfAnotherLetter (letters : Nat) (abbreviation : Prop) : 0<letters → (¬exception «rabbi-yehoshua-ben-beteira» letters abbreviation ∧ exception «rabbi-yehoshua-ben-beteira» (letters+1) False ↔ letters=1 ∧ ¬abbreviation) := by
  unfold exception at *
  grind

end Talmud.OneLetterAbbreviation

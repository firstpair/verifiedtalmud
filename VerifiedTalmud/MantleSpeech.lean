import VerifiedTalmud.Catalog

namespace Talmud.MantleSpeech
open Catalog
set_option autoImplicit false

def appearance (p : Person) (s i : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (s → i)

theorem care (s i : Prop) (h : appearance «rav-yehudah-b-yechezkel» s i) (k : ¬i) : ¬s ∧ appearance «rav-yehudah-b-yechezkel» False i := by
  unfold appearance at *
  grind

theorem distinction : appearance «rav-yehudah-b-yechezkel» True True ∧ appearance «rav-yehudah-b-yechezkel» False True ∧ ¬appearance «rav-yehudah-b-yechezkel» True False := by
  unfold appearance at *
  grind

end Talmud.MantleSpeech

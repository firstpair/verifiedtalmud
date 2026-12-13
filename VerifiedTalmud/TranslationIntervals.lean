import VerifiedTalmud.Catalog

namespace Talmud.TranslationIntervals
open Catalog

/- SOURCE: Sotah 39b:5.
MODELING: Hisda through Zeira requires waiting for the current verse and then the translation. Assume nonnegative translation duration. Equality permits immediate handoff. -/

def orderRule (p : Person) (verseEnd : Nat) (startTranslation : Nat) (endTranslation : Nat) (nextVerse : Nat) := p=«rav-chisda» ∧ verseEnd≤startTranslation ∧ startTranslation≤endTranslation ∧ endTranslation≤nextVerse

theorem availableTime (verseEnd : Nat) (startTranslation : Nat) (endTranslation : Nat) (nextVerse : Nat) : orderRule «rav-chisda» verseEnd startTranslation endTranslation nextVerse → endTranslation-startTranslation≤nextVerse-verseEnd := by
  unfold orderRule at *
  grind

theorem noSpareTime (verseEnd : Nat) (startTranslation : Nat) (endTranslation : Nat) (nextVerse : Nat) : orderRule «rav-chisda» verseEnd startTranslation endTranslation nextVerse → (endTranslation-startTranslation=nextVerse-verseEnd ↔ verseEnd=startTranslation ∧ endTranslation=nextVerse) := by
  unfold orderRule at *
  grind

end Talmud.TranslationIntervals

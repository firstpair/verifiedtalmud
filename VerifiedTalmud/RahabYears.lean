import VerifiedTalmud.Catalog
/-! Zevachim 116b:1–2. SOURCE: ten at the Exodus,
forty years in the wilderness, conversion after fifty years.
MODEL: elapsed whole years from birth, conversion at or after the end.
No identification of the dates from the age figures alone. -/
namespace Talmud.RahabYears
open Catalog

def chronology (p : Person) (birth exodus finish conversion : Nat) :=
  p=«rahab» ∧ birth+10=exodus ∧ exodus+40=finish ∧ finish≤conversion

theorem endAge (b e f c : Nat) (h : chronology «rahab» b e f c) :
    f=b+50 ∧ c-b≥50 := by
  unfold chronology at h
  omega

theorem excess (b e f c : Nat) (h : chronology «rahab» b e f c) :
    c-b=50+(c-f) := by
  have := endAge _ _ _ _ h
  unfold chronology at h
  omega

theorem sameYear (b e f c : Nat) (h : chronology «rahab» b e f c) :
    c-b=50 ↔ f=c := by
  have := endAge _ _ _ _ h
  omega

theorem possibleDelay (b d : Nat) :
    chronology «rahab» b (b+10) (b+50) (b+50+d) := by
  simp [chronology]

end Talmud.RahabYears

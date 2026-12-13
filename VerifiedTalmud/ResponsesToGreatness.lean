import VerifiedTalmud.Catalog
/-! Chullin 89a:6–7. Enumerate the named speakers in the two
contrasting groups of quotations. Moses and Aaron share a response.
The partition applies only to these cited examples. -/
namespace Talmud.ResponsesToGreatness
open Catalog

def tyre : List String := ["לחירם", "מלך", "צור", "אמר", "(יחזקאל", "כח,", "ב)", "מושב", "אלהים", "ישבתי", "בלב", "ימים"]

def humble := [«abraham»,«moses»,«aaron»,«king-david»]
def proud := [«nimrod»,«pharaoh»,«sennacherib»,«nebuchadnezzar»,«hiram»]
theorem disjoint (p : Person) (h : p ∈ humble) : p ∉ proud := by
  simp [humble] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide
theorem totals : (humble ++ proud).Nodup ∧ proud.length = humble.length+1 := by decide
theorem lastKing (p : Person) :
    p ∈ proud ∧ p ∉ [«nimrod»,«pharaoh»,«sennacherib»,«nebuchadnezzar»] ↔ p = «hiram» := by
  have : «hiram» ∉ [«nimrod»,«pharaoh»,«sennacherib»,«nebuchadnezzar»] := by decide
  simp [proud] at *
  grind
theorem noOverlap (p : Person) (h : p ∈ [«moses»,«aaron»]) :
    p ∉ proud ∧ p ∈ humble := by
  have a : p ∈ humble := by simp [humble] ; simp at h ; grind
  exact ⟨disjoint p a,a⟩

end Talmud.ResponsesToGreatness

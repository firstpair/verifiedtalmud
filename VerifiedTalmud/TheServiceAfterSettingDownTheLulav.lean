import VerifiedTalmud.Catalog
/-! 3a:10. Index evening, morning and additional services of the Eighth Day by zero, one and two. The baraita’s Rabbi Yehoshua starts at the evening after laying down the lulav. The report under examination excludes morning. Assume mention continues once begun. The two observations uniquely require index two, excluding this proposed identification. -/
namespace Talmud.TheServiceAfterSettingDownTheLulav
open Catalog

def words : List String := ["אלא", "ר'", "יהושע", "דברייתא", "האמר", "משעת", "הנחתו"]

abbrev mentions921 (start service : Nat) := start ≤ service

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 2).take 1 = ["יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 7 = ["אלא", "ר'", "יהושע", "דברייתא", "האמר", "משעת", "הנחתו"]) ∧
    (mentions921 0 1 ∧ ¬ mentions921 2 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (start : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 5).take 2 = ["משעת", "הנחתו"]) ∧
    (¬ mentions921 start 1 ∧ mentions921 start 2 ↔ start = 2) := by
  refine ⟨by decide, ?_⟩
  unfold mentions921
  omega

end Talmud.TheServiceAfterSettingDownTheLulav

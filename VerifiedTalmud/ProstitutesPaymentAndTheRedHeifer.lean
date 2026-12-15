import VerifiedTalmud.Catalog
/-! 46b:5. Codes: 0 excludes the red heifer, 1 includes the beaten plates. The first view excludes the heifer, which is not brought to the Temple; ר״א is left unnamed because the abbreviation could be Eliezer or Elazar. They include the gold plates used as a prostitute’s payment, which may not be hung in the Temple. -/
namespace Talmud.ProstitutesPaymentAndTheRedHeifer
open Catalog

def words : List String := ["ואי", "משום", "בית", "ה'", "אלהיך", "מיבעי", "ליה", "לכדתניא", "בית", "ה'", "אלהיך", "פרט", "לפרה", "שאינה", "באה", "לבית", "דברי", "ר\"א", "וחכ\"א", "לרבות", "את", "הריקועים"]

abbrev verseTeaches (eliezerView : Bool) : Nat := if eliezerView then 0 else 1

theorem textualCase  :
    ((words.drop 11).take 5 = ["פרט", "לפרה", "שאינה", "באה", "לבית"]) ∧
    (verseTeaches true = 0 ∧ verseTeaches false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 4 = ["וחכ\"א", "לרבות", "את", "הריקועים"]) ∧
    (verseTeaches false ≠ verseTeaches true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProstitutesPaymentAndTheRedHeifer

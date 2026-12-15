import VerifiedTalmud.Catalog
/-! 97a:7. Aaron’s staff swallowed their staffs, after it had turned back into a staff. A miracle within a miracle: the staff that had been a snake swallowed them as a staff, two miracles. Plain Rabbi Elazar is taken to be Rabbi Elazar ben Pedat. -/
namespace Talmud.AaronsStaffSwallowedTheirStaffs
open Catalog

def words : List String := ["(שמות", "ז,", "יב)", "ויבלע", "מטה", "אהרן", "את", "מטותם", "א\"ר", "אלעזר", "נס", "בתוך", "נס:"]

abbrev swallowed (aaronStaff asStaff : Bool) : Bool := aaronStaff && asStaff
abbrev miracles (becameSnake swallowedAsStaff : Bool) : Nat := (if becameSnake then 1 else 0) + (if swallowedAsStaff then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 9).take 1 = ["אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 5 = ["ויבלע", "מטה", "אהרן", "את", "מטותם"]) ∧
    (swallowed true true = true ∧ swallowed true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 10).take 2 = ["נס", "בתוך"]) ∧
    (miracles true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AaronsStaffSwallowedTheirStaffs

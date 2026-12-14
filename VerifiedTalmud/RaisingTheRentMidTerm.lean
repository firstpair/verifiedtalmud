import VerifiedTalmud.Catalog
/-! 101b:9. The flags record that the tenant cannot be made to leave now and that the rent is raised on him. A true flag means houses in general became dearer. -/
namespace Talmud.RaisingTheRentMidTerm
open Catalog

def words : List String := ["אמר", "רב", "הונא", "ואם", "בא", "לרבות", "בדמיה", "מרבה", "א\"ל", "רב", "נחמן", "האי", "לנקטיה", "בכובסיה", "דלשבקיה", "לגלימא", "לא", "צריכא", "דאייקור", "בתי:"]

abbrev pressed (cannotLeave raised : Bool) := cannotLeave && raised
abbrev fairRaise (housesDearer : Bool) := housesDearer

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 1 = ["הונא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 10).take 1 = ["נחמן"]) else
  false

theorem textualCase (c r : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 3).take 5 = ["ואם", "בא", "לרבות", "בדמיה", "מרבה"]) ∧
    (pressed c r = true ↔ c = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 16).take 3 = ["לא", "צריכא", "דאייקור"]) ∧
    (fairRaise d = false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RaisingTheRentMidTerm

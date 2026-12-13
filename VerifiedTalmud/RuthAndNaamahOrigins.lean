import VerifiedTalmud.Catalog
/-! 38b:2. The reply distinguishes Ruth of Moab from Naamah of Ammon. The model of the reply associates an origin with exactly these two women. -/
namespace Talmud.RuthAndNaamahOrigins
open Catalog

def words : List String := ["אמר", "לו", "הקב\"ה", "לא", "כשעלתה", "על", "דעתך", "עלתה", "על", "דעתי", "שתי", "פרידות", "טובות", "יש", "לי", "להוציא", "מהן", "רות", "המואביה", "ונעמה", "העמונית"]

def origin (p : Person) := if p = «ruth» then some "מואב" else if p = «naamah-the-ammonite» then some "עמון" else none

def inPassage (p : Person) : Bool :=
  if p = «ruth» then decide ((words.drop 17).take 1 = ["רות"]) else
  if p = «naamah-the-ammonite» then decide ((words.drop 19).take 1 = ["ונעמה"]) else
  false

theorem textualCase  :
    (inPassage «ruth» = true ∧
     inPassage «naamah-the-ammonite» = true ∧
     (words.drop 17).take 4 = ["רות", "המואביה", "ונעמה", "העמונית"]) ∧
    (origin «ruth» = some "מואב" ∧ origin «naamah-the-ammonite» = some "עמון" ∧ origin «ruth» ≠ origin «naamah-the-ammonite») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Person) :
    (inPassage «ruth» = true ∧
     inPassage «naamah-the-ammonite» = true ∧
     (words.drop 10).take 7 = ["שתי", "פרידות", "טובות", "יש", "לי", "להוציא", "מהן"]) ∧
    ((origin p).isSome = true ↔ p = «ruth» ∨ p = «naamah-the-ammonite») := by
  refine ⟨by decide, ?_⟩
  unfold origin
  split <;> simp_all

end Talmud.RuthAndNaamahOrigins

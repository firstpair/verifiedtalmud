import VerifiedTalmud.Catalog
/-! 64a:7. A true flag means the man asked to perform the release ceremony and a false flag that he asked to marry her. The ruling distinguishes exactly these two claims. -/
namespace Talmud.ClaimToReleaseOrMarry
open Catalog

def words : List String := ["ה\"נ", "שומרת", "יבם", "בבאה", "מחמת", "טענה", "אלא", "אידי", "ואידי", "שתבע", "הוא", "ולא", "קשיא", "כאן", "לחלוץ", "וכאן", "לייבם", "דאמר", "ר'", "פדת", "אמר", "ר'", "יוחנן", "תבע", "לחלוץ", "נזקקין", "לו", "תבע", "לייבם", "אין", "נזקקין", "לו"]

abbrev attended (release : Bool) := release

def inPassage (p : Person) : Bool :=
  if p = «rabbi-pedat» then decide ((words.drop 19).take 1 = ["פדת"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 22).take 1 = ["יוחנן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 4 = ["תבע", "לחלוץ", "נזקקין", "לו"]) ∧
    (attended r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 5 = ["תבע", "לייבם", "אין", "נזקקין", "לו"]) ∧
    (attended a ≠ attended b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ClaimToReleaseOrMarry

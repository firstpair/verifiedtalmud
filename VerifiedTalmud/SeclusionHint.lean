import VerifiedTalmud.Catalog
/-! 21b:2. A true flag marks a son with his mother. The rhetorical question assumes that either kind of brother can. That makes the mention of the mother’s son available for another lesson. -/
namespace Talmud.SeclusionHint
open Catalog

def words : List String := ["יחוד", "דאורייתא", "הוא", "דאמר", "ר'", "יוחנן", "משום", "ר'", "שמעון", "בן", "יהוצדק", "רמז", "לייחוד", "מן", "התורה", "מניין", "שנאמר", "(דברים", "יג,", "ז)", "כי", "יסיתך", "אחיך", "בן", "אמך", "וכי", "בן", "אם", "מסית", "בן", "אב", "אינו", "מסית", "אלא", "לומר", "לך", "בן", "מתייחד", "עם", "אמו", "ואין", "אחר", "מתייחד", "עם", "כל", "עריות", "שבתורה"]

abbrev secluded (son : Bool) := son
abbrev entices (maternal paternal : Bool) := maternal || paternal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-yehotsadak» then decide ((words.drop 8).take 3 = ["שמעון", "בן", "יהוצדק"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 36).take 7 = ["בן", "מתייחד", "עם", "אמו", "ואין", "אחר", "מתייחד"]) ∧
    (secluded s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 25).take 8 = ["וכי", "בן", "אם", "מסית", "בן", "אב", "אינו", "מסית"]) ∧
    (entices false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SeclusionHint

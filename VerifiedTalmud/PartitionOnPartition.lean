import VerifiedTalmud.Catalog
/-! 25a:10–12. One says the partition helps and the other says it does not. Rav Hamnuna is not linked because two sages bear the name. The flags mark use for Shabbat and use to acquire a convert’s ownerless property. -/
namespace Talmud.PartitionOnPartition
open Catalog

def paragraph10 : List String := ["פחות", "מג'", "או", "על", "שפת", "התל", "רב", "חסדא", "ורב", "המנונא", "חד", "אמר", "הועיל", "וחד", "אמר", "לא", "הועיל"]
def paragraph11 : List String := ["תסתיים", "דרב", "חסדא", "אמר", "הועיל", "דאתמר", "העושה", "מחיצה", "על", "גבי", "מחיצה", "אמר", "רב", "חסדא", "בשבת", "הועיל"]
def paragraph12 : List String := ["בנכסי", "הגר", "לא", "קנה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev split (a b : Bool) := a != b
abbrev effective (forShabbat forConvertProperty : Bool) := forShabbat && !forConvertProperty

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 7).take 1 = ["חסדא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 10).take 7 = ["חד", "אמר", "הועיל", "וחד", "אמר", "לא", "הועיל"]) ∧
    (split a b = true ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (s c : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 31).take 2 = ["בשבת", "הועיל"] ∧
     (words.drop 33).take 4 = ["בנכסי", "הגר", "לא", "קנה"]) ∧
    (effective s c = true ↔ s = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.PartitionOnPartition

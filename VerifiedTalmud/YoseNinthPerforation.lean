import VerifiedTalmud.Catalog
/-! 43a:3. The eight categories are held fixed. Rabbi Yose son of Judah adds the gallbladder. Compare two tallies using the same eight uncontested entries. -/
namespace Talmud.YoseNinthPerforation
open Catalog

def words : List String := ["אמר", "חייא", "בר", "רבא", "ח'", "טרפות", "יש", "בנקובה", "אם", "תאמר", "ט'", "מרה", "ר'", "יוסי", "ברבי", "יהודה", "קתני", "לה", "דתניא", "ניקבה", "הקיבה", "ניקבו", "הדקים", "טרפה", "רבי", "יוסי", "בר'", "יהודה", "אומר", "אף", "ניקבה", "המרה"]

def tally (includeGall : Bool) : Nat := 8 + includeGall.toNat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 13).take 1 = ["יוסי"]) else
  false

theorem textualCase (gall : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 4).take 4 = ["ח'", "טרפות", "יש", "בנקובה"] ∧
     (words.drop 8).take 4 = ["אם", "תאמר", "ט'", "מרה"] ∧
     (words.drop 24).take 8 = ["רבי", "יוסי", "בר'", "יהודה", "אומר", "אף", "ניקבה", "המרה"]) ∧
    (tally gall = 9 ↔ gall = true) := by
  refine ⟨by decide, ?_⟩
  cases gall <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 11).take 7 = ["מרה", "ר'", "יוסי", "ברבי", "יהודה", "קתני", "לה"] ∧
     (words.drop 29).take 3 = ["אף", "ניקבה", "המרה"]) ∧
    (tally a = tally b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.YoseNinthPerforation

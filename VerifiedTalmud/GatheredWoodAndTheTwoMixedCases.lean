import VerifiedTalmud.Catalog
/-! 31a:3. In Rabbi Shimon ben Elazar’s report the names denote the schools. Beit Shammai requires both features and Beit Hillel accepts either. This models his report alone. Compare the effect of gathering the same wood in each location. In an enclosure only the stricter school changes its answer. -/
namespace Talmud.GatheredWoodAndTheTwoMixedCases
open Catalog

def words : List String := ["דתניא", "א\"ר", "שמעון", "בן", "אלעזר", "לא", "נחלקו", "בית", "שמאי", "ובית", "הלל", "על", "המפוזרים", "שבשדות", "שאין", "מביאין", "ועל", "המכונסין", "שבקרפף", "שמביאין", "על", "מה", "נחלקו", "על", "המפוזרין", "שבקרפף", "ועל", "המכונסין", "שבשדות", "שבית", "שמאי", "אומרים", "לא", "יביא", "ובית", "הלל", "אומרים", "יביא"]

abbrev mayBring2043 (lenient gathered enclosed : Bool) := if lenient then gathered || enclosed else gathered && enclosed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 1).take 4 = ["א\"ר", "שמעון", "בן", "אלעזר"]) else
  if p = «shammai» then decide ((words.drop 7).take 2 = ["בית", "שמאי"]) else
  if p = «hillel» then decide ((words.drop 9).take 2 = ["ובית", "הלל"]) else
  false

theorem textualCase (g e : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «shammai» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 5).take 15 = ["לא", "נחלקו", "בית", "שמאי", "ובית", "הלל", "על", "המפוזרים", "שבשדות", "שאין", "מביאין", "ועל", "המכונסין", "שבקרפף", "שמביאין"]) ∧
    (mayBring2043 false g e = mayBring2043 true g e ↔ g = e) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «shammai» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 20).take 9 = ["על", "מה", "נחלקו", "על", "המפוזרין", "שבקרפף", "ועל", "המכונסין", "שבשדות"]) ∧
    ((mayBring2043 true false e ≠ mayBring2043 true true e ∧ mayBring2043 false false e = mayBring2043 false true e) ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.GatheredWoodAndTheTwoMixedCases

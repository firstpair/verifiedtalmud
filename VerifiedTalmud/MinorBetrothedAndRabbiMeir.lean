import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 66b:7. 2 stands for stoning and 1 for strangulation. According to Rav, Rabbi Meir excludes intercourse with a betrothed minor from stoning only, so strangulation remains. Rav rejects the option of total exemption: in every case some execution applies. -/
namespace Talmud.MinorBetrothedAndRabbiMeir
open Catalog

def words : List String := ["בעא", "מיניה", "ר'", "יעקב", "בר", "אדא", "מרב", "בא", "על", "הקטנה", "מאורסה", "לר\"מ", "מהו", "לגמרי", "ממעיט", "ליה", "או", "מסקילה", "ממעיט", "ליה", "א\"ל", "מסתברא", "מסקילה", "ממעט", "ליה"]

abbrev execution (minor betrothedVirgin : Bool) : Nat := if betrothedVirgin then (if minor then 1 else 2) else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-adda» then decide ((words.drop 3).take 3 = ["יעקב", "בר", "אדא"]) else
  if p = «rav» then decide ((words.drop 6).take 1 = ["מרב"]) else
  if p = «rabbi-meir» then decide ((words.drop 11).take 1 = ["לר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yaakov-b-adda» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 22).take 3 = ["מסקילה", "ממעט", "ליה"]) ∧
    (execution true true = 1 ∧ execution false true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yaakov-b-adda» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 13).take 3 = ["לגמרי", "ממעיט", "ליה"]) ∧
    (decide (execution a b ≥ 1) = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MinorBetrothedAndRabbiMeir

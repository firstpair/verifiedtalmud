import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 78a:7. Compare the sufficient conditions expressly mentioned without assuming the first speakers rejected every other case. Both earlier reports mention suspension. Hold that feature fixed and compare tied with untied. -/
namespace Talmud.SuspendedBasketContrast
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "כגון", "שהיתה", "קלתה", "תלויה", "בה", "וכן", "אמר", "ר'", "אלעזר", "אמר", "רבי", "אושעיא", "כגון", "שהיתה", "קלתה", "תלויה", "בה", "ור'", "שמעון", "בן", "לקיש", "אמר", "קשורה", "אע\"פ", "שאינה", "תלויה"]

abbrev extended (hanging tied : Bool) := hanging || tied

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 16).take 1 = ["אושעיא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 25).take 1 = ["לקיש"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 12).take 2 = ["ר'", "אלעזר"]) else
  false

theorem textualCase (h t : Bool) :
    (participant «rabbi-elazar-b-pedat» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 5).take 5 = ["כגון", "שהיתה", "קלתה", "תלויה", "בה"] ∧
     (words.drop 27).take 4 = ["קשורה", "אע\"פ", "שאינה", "תלויה"]) ∧
    (extended h t ≠ h ↔ t = true ∧ h = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> cases t <;> decide

theorem consequence (h : Bool) :
    (participant «rabbi-elazar-b-pedat» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "יהודה", "אמר", "שמואל"] ∧
     (words.drop 14).take 3 = ["אמר", "רבי", "אושעיא"]) ∧
    (extended h true = extended h false ↔ h = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.SuspendedBasketContrast

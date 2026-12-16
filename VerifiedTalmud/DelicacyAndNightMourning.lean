import VerifiedTalmud.Catalog
/-! 16b:8. The explanation cites Amos for the day and treats night as rabbinic. Follow the aligned reading Rabban Gamliel while preserving the parenthetical variant. Model this exception only. The Sages did not impose this bathing restriction on the delicate mourner at night. -/
namespace Talmud.DelicacyAndNightMourning
open Catalog

def words : List String := ["גמ׳", "מ\"ט", "דרבן", "(שמעון", "בן)", "גמליאל", "קסבר", "אנינות", "לילה", "דרבנן", "דכתיב", "(עמוס", "ח,", "י)", "ואחריתה", "כיום", "מר", "ובמקום", "אסטניס", "לא", "גזרו", "ביה", "רבנן:"]

abbrev restricted140 (night delicate : Bool) := !night || !delicate

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 2).take 4 = ["דרבן", "(שמעון", "בן)", "גמליאל"]) else
  if p = «amos» then decide ((words.drop 11).take 1 = ["(עמוס"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «amos» = true ∧
     (words.drop 6).take 4 = ["קסבר", "אנינות", "לילה", "דרבנן"] ∧
     (words.drop 14).take 3 = ["ואחריתה", "כיום", "מר"]) ∧
    (restricted140 false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «amos» = true ∧
     (words.drop 17).take 6 = ["ובמקום", "אסטניס", "לא", "גזרו", "ביה", "רבנן:"]) ∧
    (restricted140 true d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DelicacyAndNightMourning

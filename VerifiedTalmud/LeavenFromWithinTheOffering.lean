import VerifiedTalmud.Catalog
/-! 53b:13. The first flag marks leaven separated from the offering’s own flour, the second leaven from an aged outside dough; for Rabbi Meir (ר"מ) the leaven comes from within, so the measure is kept. Leaven from outside (first flag false, second true) changes the measure of the offering, which is the objection the Gemara examines. -/
namespace Talmud.LeavenFromWithinTheOffering
open Catalog

def words : List String := ["ר\"מ", "אומר", "השאור", "בודה", "להן", "מתוכן", "ומחמיצן", "[וכו']", "מאי", "חסירה", "או", "יתירה"]

abbrev measureChanges (leavenFromWithin agedDough : Bool) := !leavenFromWithin && agedDough

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 2 = ["ר\"מ", "אומר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 5 = ["השאור", "בודה", "להן", "מתוכן", "ומחמיצן"]) ∧
    (measureChanges true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 8).take 4 = ["מאי", "חסירה", "או", "יתירה"]) ∧
    (measureChanges false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeavenFromWithinTheOffering

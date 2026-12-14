import VerifiedTalmud.Catalog
/-! 76a:3–4. The joint sold with the head; severing below it leaves the animal fit, above it unfit. In fit the flags mark severing above the joint and at the convergence of sinews; in namedJoint they mark Ulla’s view and the joint sold with the head. The joint that corresponds to the one visible in a camel, which is not the joint sold with the head. -/
namespace Talmud.KneeJointAndConvergenceOfSinews
open Catalog

def paragraph3 : List String := ["גמ׳", "אמר", "רב", "יהודה", "אמר", "רב", "אמר", "רבי", "חייא", "למטה", "למטה", "מן", "הארכובה", "למעלה", "למעלה", "מן", "הארכובה", "באיזו", "ארכובה", "אמרו", "בארכובה", "הנמכרת", "עם", "הראש"]
def paragraph4 : List String := ["עולא", "אמר", "רבי", "אושעיא", "כנגדו", "בגמל", "ניכר"]

def words : List String := paragraph3 ++ paragraph4
abbrev fit (severedAboveKnee severedAtSinews : Bool) := !severedAboveKnee && !severedAtSinews
abbrev namedJoint (ullaView soldWithHead : Bool) := if ullaView then !soldWithHead else soldWithHead

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 2).take 1 = ["רב"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 8).take 1 = ["חייא"]) else
  if p = «ulla» then decide ((words.drop 24).take 1 = ["עולא"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 27).take 1 = ["אושעיא"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 20).take 4 = ["בארכובה", "הנמכרת", "עם", "הראש"]) ∧
    (fit false false = true ∧ fit true false = false ∧ namedJoint false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 28).take 3 = ["כנגדו", "בגמל", "ניכר"]) ∧
    (namedJoint true true = false ∧ namedJoint true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KneeJointAndConvergenceOfSinews

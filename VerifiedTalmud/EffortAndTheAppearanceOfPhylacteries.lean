import VerifiedTalmud.Catalog
/-! 96b:12. Compare a test using appearance alone with the old-item qualification in Rava’s objection. Fix the other conditions for bringing the find indoors. Hold the resemblance fixed. Failure of the test records exemption, without identifying the object as an amulet. -/
namespace Talmud.EffortAndTheAppearanceOfPhylacteries
open Catalog

def words : List String := ["אמר", "רבא", "וכי", "אדם", "טורח", "לעשות", "קמיע", "כמין", "תפילין", "דתנן", "במה", "דברים", "אמורים", "בישנות", "אבל", "בחדשות", "פטור"]

abbrev distinguish (old looksRight : Bool) := old && looksRight

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (o a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 9 = ["אמר", "רבא", "וכי", "אדם", "טורח", "לעשות", "קמיע", "כמין", "תפילין"] ∧
     (words.drop 10).take 7 = ["במה", "דברים", "אמורים", "בישנות", "אבל", "בחדשות", "פטור"]) ∧
    (distinguish o a ≠ a ↔ o = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases a <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 10).take 7 = ["במה", "דברים", "אמורים", "בישנות", "אבל", "בחדשות", "פטור"]) ∧
    (distinguish true true = true ∧ distinguish false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EffortAndTheAppearanceOfPhylacteries

import VerifiedTalmud.Catalog
/-! 30b:6. The flags record absorption with heat and purging with boiling water in a primary vessel. Rav Huna son of Rav Yehoshua requires boiling water in a primary vessel for a wooden ladle. -/
namespace Talmud.AbsorbedSoPurged
open Catalog

def words : List String := ["אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "עץ", "פרור", "מגעילו", "ברותחין", "ובכלי", "ראשון", "קסבר", "כבולעו", "כך", "פולטו"]

abbrev purged (absorbedHot purgedHot : Bool) := !absorbedHot || purgedHot

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 2).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 13).take 3 = ["כבולעו", "כך", "פולטו"]) ∧
    (purged true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 8).take 4 = ["מגעילו", "ברותחין", "ובכלי", "ראשון"]) ∧
    (purged a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AbsorbedSoPurged

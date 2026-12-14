import VerifiedTalmud.Catalog
/-! 94a:14. Since leprosy sprouts from the garment itself, it loosens hard leather and makes it soft. The flags say the leather is hard and that leprosy is involved; soft leather is laundered in any case. The verse proves nothing about hard leather in general: it is launderable here only because leprosy softened it. The difficulty Rava then raises is stated after this paragraph. -/
namespace Talmud.LeprosySoftensHardLeather
open Catalog

def words : List String := ["אלא", "אמר", "רבא", "צרעת", "כיון", "דמגופיה", "קא", "פרחה", "מחלחלא", "ליה", "ומשוי", "לה", "רך", "אמר", "רבא", "אי", "קשיא", "לי", "הא", "קשיא", "לי"]

abbrev launderable (hardLeather leprosy : Bool) : Bool := !hardLeather || leprosy

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["אלא", "אמר", "רבא", "צרעת"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 10 = ["צרעת", "כיון", "דמגופיה", "קא", "פרחה", "מחלחלא", "ליה", "ומשוי", "לה", "רך"]) ∧
    (launderable true true = true ∧ launderable false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 13).take 8 = ["אמר", "רבא", "אי", "קשיא", "לי", "הא", "קשיא", "לי"]) ∧
    (launderable true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeprosySoftensHardLeather

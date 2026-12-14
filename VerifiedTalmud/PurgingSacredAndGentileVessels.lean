import VerifiedTalmud.Catalog
/-! 76a:4–6. The first flag marks a vessel that absorbed forbidden food, the second one that expels permitted food. Sacred vessels absorbed permitted meat; vessels of Gentiles absorbed forbidden food and need fire. The first flag marks permitted food absorbed in a sacred vessel, the second that the meat has since become leftover (notar). When the vessel expels it, it expels forbidden food all the same. -/
namespace Talmud.PurgingSacredAndGentileVessels
open Catalog

def paragraph4 : List String := ["רמי", "ליה", "רב", "עמרם", "לרב", "ששת", "תנן", "השפודין", "והאסכלא", "מלבנן", "באור", "(והתני')", "גבי", "קדשים", "השפוד", "והאסכלא", "מגעילן", "בחמין"]
def paragraph5 : List String := ["א\"ל", "עמרם", "ברי", "מה", "ענין", "קדשים", "אצל", "גיעולי", "עובדי", "כוכבים", "הכא", "היתירא", "בלע", "התם", "איסורא", "בלע"]
def paragraph6 : List String := ["אמר", "רבא", "סוף", "סוף", "כי", "קא", "פליט", "איסורא", "קא", "פליט", "אלא", "אמר", "רבא", "מאי", "הגעלה", "נמי", "שטיפה", "ומריקה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev needsFire (absorbedForbidden expelsPermitted : Bool) : Bool := absorbedForbidden && !expelsPermitted
abbrev expelsForbidden (absorbedPermitted becameLeftover : Bool) : Bool := !absorbedPermitted || becameLeftover

def inPassage (p : Person) : Bool :=
  if p = «rav-amram» then decide ((words.drop 0).take 4 = ["רמי", "ליה", "רב", "עמרם"]) else
  if p = «rav-sheshet» then decide ((words.drop 4).take 2 = ["לרב", "ששת"]) else
  if p = «rava» then decide ((words.drop 34).take 3 = ["אמר", "רבא", "סוף"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-amram» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 28).take 6 = ["הכא", "היתירא", "בלע", "התם", "איסורא", "בלע"]) ∧
    (needsFire true false = true ∧ needsFire false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-amram» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 36).take 8 = ["סוף", "סוף", "כי", "קא", "פליט", "איסורא", "קא", "פליט"]) ∧
    (expelsForbidden true true = true ∧ expelsForbidden true false = false ∧ expelsForbidden false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.PurgingSacredAndGentileVessels

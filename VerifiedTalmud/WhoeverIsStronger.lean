import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 60b:13. The first flag records that the law was decided, the last which side it favoured. A true result means the upstream party prevails. With no ruling for either master, the stronger party prevails. -/
namespace Talmud.WhoeverIsStronger
open Catalog

def words : List String := ["אמר", "רב", "הונא", "בר", "תחליפא", "השתא", "דלא", "איתמר", "הלכתא", "לא", "כמר", "ולא", "כמר", "כל", "דאלים", "גבר"]

abbrev prevails (ruled upperStronger : Bool) (ruledForUpper : Bool) := if ruled then ruledForUpper else upperStronger

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-tahlifa» then decide ((words.drop 2).take 3 = ["הונא", "בר", "תחליפא"]) else
  false

theorem textualCase (s r : Bool) :
    (inPassage «rav-huna-b-tahlifa» = true ∧
     (words.drop 5).take 8 = ["השתא", "דלא", "איתמר", "הלכתא", "לא", "כמר", "ולא", "כמר"]) ∧
    (prevails true s r = r) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

theorem consequence (s r : Bool) :
    (inPassage «rav-huna-b-tahlifa» = true ∧
     (words.drop 13).take 3 = ["כל", "דאלים", "גבר"]) ∧
    (prevails false s r = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.WhoeverIsStronger

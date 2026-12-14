import VerifiedTalmud.Catalog
/-! 117a:5–6. At first only one who defiles or mixes teruma; later the libator too. Rabbi Avin’s father, who teaches it, has no catalog entry. A fine is not extended by analogy; the first flag marks a fine, the second that the ruling was stated. -/
namespace Talmud.LibatingAddedToDefilingAndMixing
open Catalog

def paragraph5 : List String := ["איני", "והא", "תני", "אבוה", "דרבי", "אבין", "בראשונה", "היו", "אומרים", "המטמא", "והמדמע", "חזרו", "לומר", "אף", "המנסך", "חזרו", "אין", "לא", "חזרו", "לא"]
def paragraph6 : List String := ["מאי", "טעמא", "לאו", "משום", "דלא", "גמרינן", "מקנסא"]

def words : List String := paragraph5 ++ paragraph6
abbrev liableFirst (defilesOrMixes libates : Bool) := defilesOrMixes
abbrev liableLater (defilesOrMixes libates : Bool) := defilesOrMixes || libates
abbrev extendsFine (isFine taughtThere : Bool) := !isFine || taughtThere

theorem textualCase  :
    ((words.drop 11).take 4 = ["חזרו", "לומר", "אף", "המנסך"]) ∧
    (liableFirst false true = false ∧ liableLater false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 23).take 4 = ["משום", "דלא", "גמרינן", "מקנסא"]) ∧
    (extendsFine true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.LibatingAddedToDefilingAndMixing

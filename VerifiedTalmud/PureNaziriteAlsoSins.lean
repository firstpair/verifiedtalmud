import VerifiedTalmud.Catalog
/-! 19a:6. The first flag marks an impure nazirite, the second Rabbi Elazar HaKappar’s view. The verse calls the impure nazirite a sinner; on his view a pure one sins too, by abstaining from wine. An impure nazirite begins his term again, so he abstains twice; the verse places the word where the sin is repeated. -/
namespace Talmud.PureNaziriteAlsoSins
open Catalog

def words : List String := ["והא", "בנזיר", "טמא", "כתיב", "ואנן", "אפילו", "נזיר", "טהור", "קאמרינן", "קסבר", "ר'", "אלעזר", "הקפר", "נזיר", "טהור", "נמי", "חוטא", "הוא", "והיינו", "טעמא", "דכתיב", "בנזיר", "טמא", "הואיל", "ושנה", "בחטא:"]

abbrev sinner (impure kapparView : Bool) : Bool := impure || kapparView
abbrev termsServed (impure : Bool) : Nat := if impure then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-hakappar» then decide ((words.drop 11).take 3 = ["אלעזר", "הקפר", "נזיר"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-elazar-hakappar» = true ∧
     (words.drop 13).take 5 = ["נזיר", "טהור", "נמי", "חוטא", "הוא"]) ∧
    (sinner true k = true ∧ (sinner false k = true ↔ k = true)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-hakappar» = true ∧
     (words.drop 18).take 5 = ["והיינו", "טעמא", "דכתיב", "בנזיר", "טמא"]) ∧
    (termsServed true = 2 ∧ termsServed false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PureNaziriteAlsoSins

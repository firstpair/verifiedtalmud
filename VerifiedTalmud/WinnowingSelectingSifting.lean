import VerifiedTalmud.Catalog
/-! 73b:10. The Gemara asks that they are the same labor; Abaye and Rava answer that every act performed in the Tabernacle is counted, even when similar to another. The first flag marks an act performed in the Tabernacle, the second its similarity to another labor. Only its having been performed in the Tabernacle: a similar act that was not performed there is not counted separately. -/
namespace Talmud.WinnowingSelectingSifting
open Catalog

def words : List String := ["הזורה", "הבורר", "והטוחן", "והמרקד:", "היינו", "זורה", "היינו", "בורר", "היינו", "מרקד", "אביי", "ורבא", "דאמרי", "תרוייהו", "כל", "מילתא", "דהויא", "במשכן"]

abbrev separateLabor (inTabernacle similar : Bool) : Bool := inTabernacle

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 10).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 11).take 1 = ["ורבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 6 = ["היינו", "זורה", "היינו", "בורר", "היינו", "מרקד"]) ∧
    (separateLabor true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 4 = ["כל", "מילתא", "דהויא", "במשכן"]) ∧
    (separateLabor false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WinnowingSelectingSifting

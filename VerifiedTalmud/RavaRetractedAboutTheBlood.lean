import VerifiedTalmud.Catalog
/-! 24a:8. The first flag marks a majority, the second that it is frequent. Rava says that with majority and frequency no one follows proximity. The number names the statement Rava holds: 1 the earlier one about the blood, 2 the later proof from Rabbi Ḥiyya. Rava retracted the earlier one. -/
namespace Talmud.RavaRetractedAboutTheBlood
open Catalog

def words : List String := ["והא", "רבא", "הוא", "דקאמר", "רוב", "ומצוי", "ליכא", "למ\"ד", "הדר", "ביה", "רבא", "מההיא"]

abbrev undisputedMajority (majority frequent : Bool) := majority && frequent
abbrev ravaSource (retracted : Bool) : Nat := if retracted then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["והא", "רבא", "הוא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 4 = ["רוב", "ומצוי", "ליכא", "למ\"ד"]) ∧
    (undisputedMajority true true = true ∧ undisputedMajority true false = false ∧ undisputedMajority false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 8).take 4 = ["הדר", "ביה", "רבא", "מההיא"]) ∧
    (ravaSource true = 2 ∧ ravaSource false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaRetractedAboutTheBlood

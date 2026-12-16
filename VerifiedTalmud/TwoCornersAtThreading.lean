import VerifiedTalmud.Catalog
/-! 11b:1. On 11a Shmuel reports Rabbi Ḥiyya’s case. The proposed reading would require threading one corner at a time as well as separating the strands before tying. Compare only the two threading arrangements under the preceding interpretation. Joint threading is unobjectionable when the strands are cut apart before tying. -/
namespace Talmud.TwoCornersAtThreading
open Catalog

def words : List String := ["בעינן", "כנף", "בשעת", "פתיל", "וליכא", "קמ\"ל"]

abbrev strict909 (one separate : Bool) := one && separate
abbrev reported909 (_one separate : Bool) := separate

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["קמ\"ל"]) else
  false

theorem textualCase (one : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 5 = ["בעינן", "כנף", "בשעת", "פתיל", "וליכא"]) ∧
    (strict909 one true = true ↔ one = true) := by
  refine ⟨by decide, ?_⟩
  cases one <;> decide

theorem consequence (one separate : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 2 = ["וליכא", "קמ\"ל"]) ∧
    (strict909 one separate ≠ reported909 one separate ↔ one = false ∧ separate = true) := by
  refine ⟨by decide, ?_⟩
  cases one <;> cases separate <;> decide

end Talmud.TwoCornersAtThreading

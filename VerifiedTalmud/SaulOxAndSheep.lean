import VerifiedTalmud.Catalog
/-! 120a:9. Assume n men, each bringing one ox and one sheep. The verse then mentions each man’s ox. -/
namespace Talmud.SaulOxAndSheep
open Catalog

def words : List String := ["וכתיב", "(שמואל", "א", "יד,", "לד)", "ויאמר", "שאול", "פוצו", "בעם", "ואמרתם", "להם", "הגישו", "אלי", "איש", "שורו", "ואיש", "שיהו", "ושחטתם", "בזה", "ואכלתם", "ולא", "תחטאו", "לה'", "לאכול", "על", "הדם", "ויגישו", "כל", "העם", "איש", "שורו", "בידו", "הלילה", "וישחטו", "שם"]

def inPassage (p : Person) : Bool :=
  if p = «king-saul» then decide ((words.drop 6).take 1 = ["שאול"]) else
  false

theorem textualCase (o s n : Nat) :
    (inPassage «king-saul» = true ∧
     (words.drop 11).take 6 = ["הגישו", "אלי", "איש", "שורו", "ואיש", "שיהו"]) ∧
    (o = n → s = n → o + s = 2*n) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (o n : Nat) :
    (inPassage «king-saul» = true ∧
     (words.drop 26).take 9 = ["ויגישו", "כל", "העם", "איש", "שורו", "בידו", "הלילה", "וישחטו", "שם"]) ∧
    (o = n → 1 ≤ n → 1 ≤ o) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SaulOxAndSheep

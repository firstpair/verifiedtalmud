import VerifiedTalmud.Catalog
/-! 68a:13. The first flag marks a Canaanite maidservant, the second a free woman. Rav Huna reads “with the donkey” as a people likened to a donkey, so betrothal with her has no effect. Whatever else is assumed, the verse shows that betrothal does not take hold of the maidservant. -/
namespace Talmud.LikeTheDonkeyNoBetrothal
open Catalog

def words : List String := ["וכל", "מי", "שאין", "לה", "עליו", "וכו'", "שפחה", "כנענית", "מנלן", "אמר", "רב", "הונא", "אמר", "קרא", "(בראשית", "כב,", "ה)", "שבו", "לכם", "פה", "עם", "החמור", "עם", "הדומה", "לחמור", "אשכחן", "דלא", "תפסי", "בה", "קדושי"]

abbrev betrothalTakes (canaaniteMaid freeWoman : Bool) : Bool := freeWoman && !canaaniteMaid

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 9).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 17).take 8 = ["שבו", "לכם", "פה", "עם", "החמור", "עם", "הדומה", "לחמור"]) ∧
    (betrothalTakes true false = false ∧ betrothalTakes false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 25).take 4 = ["אשכחן", "דלא", "תפסי", "בה"]) ∧
    (betrothalTakes true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.LikeTheDonkeyNoBetrothal

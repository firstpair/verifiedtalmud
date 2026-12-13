import VerifiedTalmud.Catalog
/-! 91a:6. For Rabbi Yoḥanan’s examples of local merchandise, Rav Yosef’s ratio leaves three fifths of the original price. At that ratio the loss is exactly two fifths of the initial price, in any common units. -/
namespace Talmud.TenFallsToSix
open Catalog

def words : List String := ["א\"ר", "יוחנן", "כגון", "כלי", "פשתן", "בבבל", "ויין", "ושמן", "בארץ", "ישראל", "אמר", "רב", "יוסף", "והוא", "דזל", "וקם", "עשרה", "בשיתא"]

def atRatio (before after : Nat) := 10 * after = 6 * before

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 11).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 2).take 8 = ["כגון", "כלי", "פשתן", "בבבל", "ויין", "ושמן", "בארץ", "ישראל"] ∧
     (words.drop 13).take 5 = ["והוא", "דזל", "וקם", "עשרה", "בשיתא"]) ∧
    (atRatio a b ↔ 5*b = 3*a) := by
  refine ⟨by decide, ?_⟩
  unfold atRatio
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 16).take 2 = ["עשרה", "בשיתא"]) ∧
    (atRatio a b → 5*(a-b) = 2*a) := by
  refine ⟨by decide, ?_⟩
  unfold atRatio
  omega

end Talmud.TenFallsToSix

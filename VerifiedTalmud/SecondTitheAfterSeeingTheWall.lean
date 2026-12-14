import VerifiedTalmud.Catalog
/-! 19b:15. The flags say it was eaten outside the wall and that the produce had already seen the face of the wall. Rabbi Asi in Rabbi Yoḥanan’s name: liability begins only once it has seen the wall. The prohibition “you may not eat it within your gates” applies only where the command “you shall eat it before the Lord” applies, that is, once the produce has reached the wall. -/
namespace Talmud.SecondTitheAfterSeeingTheWall
open Catalog

def words : List String := ["אמר", "ר'", "אסי", "אמר", "ר'", "יוחנן", "מעשר", "שני", "מאימתי", "חייבין", "עליו", "משראה", "פני", "החומה", "מ\"ט", "דאמר", "קרא", "(דברים", "יב,", "יח)", "לפני", "ה'", "אלהיך", "תאכלנו", "(שנה", "בשנה)", "וכתיב", "(דברים", "יב,", "יז)", "(כי)", "לא", "תוכל", "לאכול", "בשעריך", "כל", "היכא", "דקרינן", "ביה", "לפני", "ה'", "אלהיך", "תאכלנו", "קרינן", "ביה", "לא", "תוכל", "לאכול", "בשעריך", "וכל", "היכא", "דלא", "קרינן", "ביה", "לפני", "ה'", "אלהיך", "תאכלנו", "לא", "קרינן", "ביה", "לא", "תוכל", "לאכול", "בשעריך"]

abbrev lashes (eatenOutside sawWall : Bool) : Bool := eatenOutside && sawWall

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 0).take 3 = ["אמר", "ר'", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 4 = ["אמר", "ר'", "יוחנן", "מעשר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 3 = ["משראה", "פני", "החומה"]) ∧
    (lashes true true = true ∧ lashes e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e s : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 35).take 8 = ["כל", "היכא", "דקרינן", "ביה", "לפני", "ה'", "אלהיך", "תאכלנו"]) ∧
    (lashes e true = e ∧ lashes false s = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

end Talmud.SecondTitheAfterSeeingTheWall

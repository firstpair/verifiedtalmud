import VerifiedTalmud.Catalog
/-! 152a:11. Track the three successive glosses of Ecclesiastes 12:5 in this interpretation of aging. The almond and grasshopper are interpreted as bodily parts. The last image describes a waning appetite. -/
namespace Talmud.TheImagesOfTheAgingBody
open Catalog

def words : List String := ["גם", "מגבוה", "ייראו", "שאפילו", "גבשושית", "קטנה", "דומה", "עליו", "כהרי", "הרים", "וחתחתים", "בדרך", "בשעה", "שמהלך", "בדרך", "נעשו", "לו", "תוהים", "וינאץ", "השקד", "זו", "קליבוסת", "ויסתבל", "החגב", "אלו", "עגבות", "ותפר", "האביונה", "זו", "חמדה"]

inductive Image1734 where | almond | grasshopper | caper deriving DecidableEq
inductive Gloss1734 where | hip | buttocks | desire deriving DecidableEq
abbrev gloss1734 : Image1734 → Gloss1734 | .almond => .hip | .grasshopper => .buttocks | .caper => .desire

theorem textualCase (a b : Image1734) :
    ((words.drop 18).take 4 = ["וינאץ", "השקד", "זו", "קליבוסת"] ∧
     (words.drop 22).take 4 = ["ויסתבל", "החגב", "אלו", "עגבות"] ∧
     (words.drop 26).take 4 = ["ותפר", "האביונה", "זו", "חמדה"]) ∧
    (gloss1734 a = gloss1734 b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (i : Image1734) :
    ((words.drop 26).take 4 = ["ותפר", "האביונה", "זו", "חמדה"]) ∧
    (gloss1734 i = .desire ↔ i = .caper) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TheImagesOfTheAgingBody

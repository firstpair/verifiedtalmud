import VerifiedTalmud.Catalog
/-! 5a:19. The flags record the word covenant in both verses and the effect of salt on meat. Both the common term and the effect in the source case are required. -/
namespace Talmud.SaltAndSufferingCovenant
open Catalog

def words : List String := ["והיינו", "דרבי", "שמעון", "בן", "לקיש", "דאמר", "רשב\"ל", "נאמר", "ברית", "במלח", "ונאמר", "ברית", "ביסורין", "נאמר", "ברית", "במלח", "דכתיב", "(ויקרא", "ב,", "יג)", "ולא", "תשבית", "מלח", "ברית", "ונאמר", "ברית", "ביסורין", "דכתיב", "(דברים", "כח,", "סט)", "אלה", "דברי", "הברית", "מה", "ברית", "האמור", "במלח", "מלח", "ממתקת", "את", "הבשר", "אף", "ברית", "האמור", "ביסורין", "יסורין", "ממרקין", "כל", "עונותיו", "של", "אדם:"]

abbrev cleanses (sharedWord effect : Bool) := sharedWord && effect

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 2).take 3 = ["שמעון", "בן", "לקיש"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 7).take 6 = ["נאמר", "ברית", "במלח", "ונאמר", "ברית", "ביסורין"]) ∧
    (cleanses true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (s e : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 38).take 14 = ["מלח", "ממתקת", "את", "הבשר", "אף", "ברית", "האמור", "ביסורין", "יסורין", "ממרקין", "כל", "עונותיו", "של", "אדם:"]) ∧
    (cleanses s e = true ↔ s = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

end Talmud.SaltAndSufferingCovenant

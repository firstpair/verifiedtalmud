import VerifiedTalmud.Catalog
/-! 16a:15. Read the grant as covering all four petitions including deliverance from pain. The model tracks the scope of the quotation. Use the last request as a counterexample to an incomplete grant. -/
namespace Talmud.TheAnswerToJabez
open Catalog

def words : List String := ["ומנלן", "שענאו", "אל", "דכתיב", "(דברי", "הימים", "א", "ד,", "י)", "ויקרא", "יעבץ", "לאלהי", "ישראל", "לאמור", "אם", "ברך", "תברכני", "והרבית", "את", "גבולי", "והיתה", "ידך", "(עמדי", "ועשה", "מרעתי)", "לבלתי", "עצבי", "ויבא", "אלהים", "את", "אשר", "שאל"]

inductive Request where | blessing | enlargement | assistance | relief deriving DecidableEq
abbrev answered (granted : Request → Prop) := ∀ r, granted r

def inPassage (p : Person) : Bool :=
  if p = «yavets» then decide ((words.drop 9).take 2 = ["ויקרא", "יעבץ"]) else
  false

theorem textualCase (g : Request → Prop) :
    (inPassage «yavets» = true ∧
     (words.drop 14).take 6 = ["אם", "ברך", "תברכני", "והרבית", "את", "גבולי"] ∧
     (words.drop 20).take 2 = ["והיתה", "ידך"] ∧
     (words.drop 27).take 5 = ["ויבא", "אלהים", "את", "אשר", "שאל"]) ∧
    (answered g ↔ (g .blessing ∧ g .enlargement ∧ g .assistance ∧ g .relief)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h; exact ⟨h _, h _, h _, h _⟩
  · rintro ⟨a,b,c,d⟩ r; cases r <;> assumption

theorem consequence  :
    (inPassage «yavets» = true ∧
     (words.drop 25).take 7 = ["לבלתי", "עצבי", "ויבא", "אלהים", "את", "אשר", "שאל"]) ∧
    (¬ answered (fun r => r ≠ .relief)) := by
  refine ⟨by decide, ?_⟩
  intro h; exact h .relief rfl

end Talmud.TheAnswerToJabez

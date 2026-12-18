import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 5a:2. In the sequence attributed to Resh Lakish, the instruction to recite Shema is reached when neither the first effort nor study has succeeded. The final stage of remembering mortality is reached only after all three earlier responses fail. -/
namespace Talmud.SequenceAgainstImpulse
open Catalog

def words : List String := ["א\"ר", "לוי", "בר", "חמא", "אמר", "ר\"ש", "בן", "לקיש", "לעולם", "ירגיז", "אדם", "יצר", "טוב", "על", "יצר", "הרע", "שנא'", "(תהלים", "ד,", "ה)", "רגזו", "ואל", "תחטאו.", "אם", "נצחו", "מוטב", "ואם", "לאו", "יעסוק", "בתורה", "שנאמר", "אמרו", "בלבבכם", "אם", "נצחו", "מוטב", "ואם", "לאו", "יקרא", "קריאת", "שמע", "שנאמר", "על", "משכבכם", "אם", "נצחו", "מוטב", "ואם", "לאו", "יזכור", "לו", "יום", "המיתה", "שנאמר", "ודומו", "סלה."]

def stage (urge study shema : Bool) : Nat := if urge then 1 else if study then 2 else if shema then 3 else 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 3 = ["ר\"ש", "בן", "לקיש"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-levi-b-hama» then decide ((words.drop 1).take 3 = ["לוי", "בר", "חמא"]) else
  false

theorem textualCase (a b c : Bool) :
    (participant «rabbi-levi-b-hama» = true) ∧
    ((inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 23).take 7 = ["אם", "נצחו", "מוטב", "ואם", "לאו", "יעסוק", "בתורה"] ∧
     (words.drop 33).take 8 = ["אם", "נצחו", "מוטב", "ואם", "לאו", "יקרא", "קריאת", "שמע"]) ∧
    (3 ≤ stage a b c ↔ a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (a b c : Bool) :
    (participant «rabbi-levi-b-hama» = true) ∧
    ((inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 44).take 9 = ["אם", "נצחו", "מוטב", "ואם", "לאו", "יזכור", "לו", "יום", "המיתה"]) ∧
    (stage a b c = 4 ↔ a = false ∧ b = false ∧ c = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.SequenceAgainstImpulse

import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WarningSources
open Catalog

/- SOURCE: Makkot 14b:6–12.
MODELING: Compare sources for the warning on sacred food. Distinguish Lakish’s reading of the contact verse from Yohanan’s transmitted verbal analogy. These are proof routes only. -/

def derives (p : Person) (verse : Prop) (analogy : Prop) :=
 (p=«rabbi-shimon-b-lakish» ∧ (verse)) ∨ (p=«rabbi-yochanan-b-napacha» ∧ (analogy))

def attribution8 : List String := ["רבי", "יוחנן", "אומר", "תני", "ברדלא", "אתיא", "טומאתו", "טומאתו", "כתיב", "הכא", "וטומאתו", "עליו", "ונכרתה", "וכתיב", "התם", "(במדבר", "יט,", "יג)", "טמא", "יהיה", "עוד", "טומאתו", "בו", "מה", "להלן", "עונש", "ואזהרה", "אף", "כאן", "עונש", "ואזהרה"]
def attribution10 : List String := ["וריש", "לקיש", "אזהרה", "לתרומה", "מנא", "ליה", "נפקא", "ליה", "(ויקרא", "כב,", "ד)", "מאיש", "איש", "מזרע", "אהרן", "והוא", "צרוע", "או", "זב", "אי", "זהו", "דבר", "שהוא", "שוה", "בזרעו", "של", "אהרן", "הוי", "אומר", "זו", "תרומה", "ואידך", "ההוא", "לאכילה", "והא", "לנגיעה"]

def participant (p : Person) : Bool :=
  if p = «bardela-impurity» then decide ((attribution8.drop 4).take 1 = ["ברדלא"]) else
  if p = «aaron» then decide ((attribution10.drop 13).take 2 = ["מזרע", "אהרן"]) else
  false

theorem contrast (verse : Prop) (analogy : Prop) : (participant «bardela-impurity» = true ∧
     participant «aaron» = true) ∧
    (¬analogy → (derives «rabbi-shimon-b-lakish» verse analogy ∧ ¬derives «rabbi-yochanan-b-napacha» verse analogy ↔ verse)) := by
  refine ⟨by decide, ?_⟩
  have ne : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold derives; grind

theorem intersection (verse : Prop) (analogy : Prop) : (participant «bardela-impurity» = true ∧
     participant «aaron» = true) ∧
    (¬derives «rabbi-shimon-b-lakish» verse analogy ∧ ¬derives «rabbi-yochanan-b-napacha» verse analogy ↔ ¬(verse ∨ analogy)) := by
  refine ⟨by decide, ?_⟩
  have ne : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold derives; grind

end Talmud.WarningSources

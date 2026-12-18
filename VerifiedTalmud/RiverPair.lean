import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RiverPair
open Catalog

/- SOURCE: Yoma 9b:17–18.
MODELING: Pappa offers alternative pairs for the encounter. Membership below is symmetric and exclusive to these proposals, with no conclusion about who actually met. -/

def pair (p a b : Person) :=
 p=«rav-pappa» ∧ ((a=«rabbi-shimon-b-lakish» ∧ b=«zeiri») ∨ (a=«zeiri» ∧ b=«rabbi-shimon-b-lakish») ∨
 (a=«rabbah-bar-bar-chanah» ∧ b=«rabbi-elazar-b-pedat») ∨ (a=«rabbi-elazar-b-pedat» ∧ b=«rabbah-bar-bar-chanah»))

def attribution18 : List String := ["אמר", "רב", "פפא", "שדי", "גברא", "בינייהו", "או", "ריש", "לקיש", "הוה", "וזעירי", "או", "רבה", "בר", "בר", "חנה", "הוה", "ור\"א", "כי", "אתא", "לקמיה", "דרבי", "יוחנן", "א\"ל", "לאו", "היינו", "טעמא", "א\"נ", "סליקו", "כולהו", "בימי", "עזרא", "לא", "הוה", "שריא", "שכינה", "במקדש", "שני", "דכתיב", "(בראשית", "ט,", "כז)", "יפת", "אלהים", "ליפת", "וישכן", "באהלי", "שם"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution18.drop 21).take 2 = ["דרבי", "יוחנן"]) else
  if p = «ezra» then decide ((attribution18.drop 31).take 1 = ["עזרא"]) else
  if p = «yefet» then decide ((attribution18.drop 44).take 1 = ["ליפת"]) else
  if p = «shem» then decide ((attribution18.drop 46).take 2 = ["באהלי", "שם"]) else
  false

theorem first (who : Person) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «ezra» = true ∧
     participant «yefet» = true ∧
     participant «shem» = true) ∧
    (pair «rav-pappa» «rabbi-shimon-b-lakish» who ↔ who=«zeiri») := by
  refine ⟨by decide, ?_⟩
  simp [pair,show «rabbi-shimon-b-lakish»≠«zeiri» by decide,show «rabbi-shimon-b-lakish»≠«rabbah-bar-bar-chanah» by decide,show «rabbi-shimon-b-lakish»≠«rabbi-elazar-b-pedat» by decide]

theorem second (who : Person) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «ezra» = true ∧
     participant «yefet» = true ∧
     participant «shem» = true) ∧
    (pair «rav-pappa» who «rabbah-bar-bar-chanah» ↔ who=«rabbi-elazar-b-pedat») := by
  refine ⟨by decide, ?_⟩
  simp [pair,show «rabbah-bar-bar-chanah»≠«zeiri» by decide,show «rabbah-bar-bar-chanah»≠«rabbi-shimon-b-lakish» by decide,show «rabbah-bar-bar-chanah»≠«rabbi-elazar-b-pedat» by decide]

end Talmud.RiverPair

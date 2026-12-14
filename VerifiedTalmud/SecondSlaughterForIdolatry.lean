import VerifiedTalmud.Catalog
/-! 81b:7–8. The flags record the two possible warnings. A warning for idolatry would bring the graver penalty and so exempt him from lashes. The opposing view, attributed by abbreviation to Reish Lakish, exempts him whether or not he was warned for idolatry. -/
namespace Talmud.SecondSlaughterForIdolatry
open Catalog

def paragraph7 : List String := ["אמר", "ליה", "רבי", "יוחנן", "זו", "אפילו", "תינוקות", "של", "בית", "רבן", "יודעין", "אותה", "אלא", "פעמים", "שאפילו", "שחט", "ראשון", "לשלחנו", "ושני", "לעבודה", "זרה", "חייב"]
def paragraph8 : List String := ["כגון", "דאתרו", "ביה", "משום", "אותו", "ואת", "בנו", "ולא", "אתרו", "בו", "משום", "עבודה", "זרה", "ור\"ש", "בן", "לקיש", "אמר", "כיון", "דכי", "אתרו", "ביה", "פטור", "כי", "לא", "אתרו", "ביה", "נמי", "פטור"]

def words : List String := paragraph7 ++ paragraph8
abbrev lashes (warnedForOffspring warnedForIdolatry : Bool) := warnedForOffspring && !warnedForIdolatry
abbrev lakishLashes (warnedForIdolatry : Bool) := warnedForIdolatry && false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 7 = ["שחט", "ראשון", "לשלחנו", "ושני", "לעבודה", "זרה", "חייב"]) ∧
    (lashes a b = true ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 39).take 11 = ["כיון", "דכי", "אתרו", "ביה", "פטור", "כי", "לא", "אתרו", "ביה", "נמי", "פטור"]) ∧
    (lakishLashes w = false ∧ lashes true false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SecondSlaughterForIdolatry

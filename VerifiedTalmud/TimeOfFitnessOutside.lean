import VerifiedTalmud.Catalog
/-! 108a:6–9. The flags record whether the defense is Rabbi’s, whether the offering had a moment of fitness, and whether the altar would accept it. On Rabbi’s defense liability turns on the moment of fitness alone; on Rabbi Elazar son of Rabbi Shimon’s defense it turns on acceptance. The same definition. Slaughter at night inside gives no moment of fitness, yet the altar accepts the offering once it ascends: exempt on Rabbi’s defense and liable on the other. Rabba places the difference in collection of the blood in a non-sacred vessel, which is modeled the same way. -/
namespace Talmud.TimeOfFitnessOutside
open Catalog

def paragraph6 : List String := ["השיב", "רבי", "תחת", "רבי", "יוסי", "הגלילי", "מה", "לשוחט", "בפנים", "ומעלה", "בחוץ", "שהיתה", "לו", "שעת", "הכושר", "תאמר", "בשוחט", "חוץ", "ומעלה", "בחוץ", "שלא", "היתה", "לו", "שעת", "הכושר"]
def paragraph7 : List String := ["השיב", "ר\"א", "בר'", "שמעון", "תחת", "ר\"י", "הגלילי", "מה", "לשוחט", "בפנים", "ומעלה", "בחוץ", "שכן", "קודש", "מקבלו", "תאמר", "בשוחט", "בחוץ", "שאין", "קודש", "מקבלו"]
def paragraph8 : List String := ["מאי", "בינייהו", "אמר", "זעירי", "שחיטת", "לילה", "איכא", "בינייהו"]
def paragraph9 : List String := ["רבה", "אמר", "קבלה", "בכלי", "חול", "איכא", "בינייהו:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev liableBy (rabbiView hadFitness sanctityAccepts : Bool) : Bool := if rabbiView then hadFitness else sanctityAccepts

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 2 = ["השיב", "רבי"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 3).take 3 = ["רבי", "יוסי", "הגלילי"]) else
  if p = «zeiri» then decide ((words.drop 48).take 2 = ["אמר", "זעירי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 54).take 2 = ["רבה", "אמר"]) else
  false

theorem textualCase (f a : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «zeiri» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 11).take 4 = ["שהיתה", "לו", "שעת", "הכושר"]) ∧
    (liableBy true f a = f ∧ liableBy false f a = a) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases a <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «zeiri» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 50).take 4 = ["שחיטת", "לילה", "איכא", "בינייהו"]) ∧
    (liableBy r false true = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TimeOfFitnessOutside

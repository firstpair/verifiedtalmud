import VerifiedTalmud.Catalog
/-! 64a:7–8. The flags mark an egg of a creeping animal and one of a snake. Rav Ukva bar Ḥama says a formed embryo of such an egg imparts impurity; Ravina objects that the egg may be a snake’s, which does not. Rav Ukva bar Ḥama is left unnamed: the catalog has only Mar Ukva bar Ḥama. Rava says one who eats the formed embryo is flogged for eating a creature that swarms upon the earth; an unformed egg brings no flogging on this ground. -/
namespace Talmud.EggOfACreepingCreature
open Catalog

def paragraph7 : List String := ["אמר", "מר", "חלבון", "וחלמון", "מעורבין", "זה", "בזה", "בידוע", "שהיא", "ביצת", "השרץ", "למאי", "הלכתא", "אמר", "רב", "עוקבא", "בר", "חמא", "לומר", "שאם", "ריקמה", "וניקבה", "(בכעדשה", "מטמא)"]
def paragraph8 : List String := ["מתקיף", "לה", "רבינא", "ודלמא", "דנחש", "היא", "אלא", "אמר", "רבא", "שאם", "ריקמה", "ואכלה", "לוקה", "עליה", "משום", "שרץ", "השורץ", "על", "הארץ"]

def words : List String := paragraph7 ++ paragraph8
abbrev impartsImpurity (creepingAnimal snake : Bool) : Bool := creepingAnimal && !snake
abbrev lashedForEating (formedEmbryo swarmingCreature : Bool) : Bool := formedEmbryo && swarmingCreature

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 24).take 3 = ["מתקיף", "לה", "רבינא"]) else
  if p = «rava» then decide ((words.drop 31).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 3 = ["שאם", "ריקמה", "וניקבה"]) ∧
    (impartsImpurity true false = true ∧ impartsImpurity c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 33).take 5 = ["שאם", "ריקמה", "ואכלה", "לוקה", "עליה"]) ∧
    (lashedForEating true true = true ∧ lashedForEating false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.EggOfACreepingCreature

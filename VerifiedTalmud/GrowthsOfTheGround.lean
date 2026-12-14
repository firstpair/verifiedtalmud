import VerifiedTalmud.Catalog
/-! 115b:20–21. The first flag marks that all the cited prohibitions grow from the ground, the second that meat cooked in milk does. Since it does not, the derivation is refuted. Once the analogy is refuted and no verse yet supplies the rule, a new source is needed. -/
namespace Talmud.GrowthsOfTheGround
open Catalog

def paragraph20 : List String := ["וליפרוך", "לכולהו", "מה", "לכולהו", "שכן", "גדולי", "קרקע"]
def paragraph21 : List String := ["אלא", "אמר", "ליה", "רב", "מרדכי", "לרב", "אשי", "הכי", "אמרינן", "משמיה", "דר\"ל"]

def words : List String := paragraph20 ++ paragraph21
abbrev refuted (allGrowFromGround meatAndMilkGrows : Bool) := allGrowFromGround && !meatAndMilkGrows
abbrev newSourceNeeded (analogyRefuted hasVerse : Bool) := analogyRefuted && !hasVerse

def inPassage (p : Person) : Bool :=
  if p = «rav-mordekhai» then decide ((words.drop 10).take 4 = ["רב", "מרדכי", "לרב", "אשי"]) else
  if p = «rav-ashi» then decide ((words.drop 12).take 3 = ["לרב", "אשי", "הכי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-mordekhai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 7 = ["וליפרוך", "לכולהו", "מה", "לכולהו", "שכן", "גדולי", "קרקע"]) ∧
    (refuted true false = true ∧ refuted g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rav-mordekhai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 7).take 9 = ["אלא", "אמר", "ליה", "רב", "מרדכי", "לרב", "אשי", "הכי", "אמרינן"]) ∧
    (newSourceNeeded true false = true ∧ newSourceNeeded false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GrowthsOfTheGround

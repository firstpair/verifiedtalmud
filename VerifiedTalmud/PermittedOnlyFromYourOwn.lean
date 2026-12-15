import VerifiedTalmud.Catalog
/-! 104b:9. First flag: the act is forbidden only by rabbinic decree; second: it is a Torah labor. They permitted only what is forbidden as שבות. Rabbi Shimon of the mishna is taken as shimon-bar-yochai. First flag: the Sages permitted the act; second: the act is a Torah labor. Whatever they permitted is from your own: never a Torah labor. -/
namespace Talmud.PermittedOnlyFromYourOwn
open Catalog

def words : List String := ["רבי", "שמעון", "אומר", "מקום", "שהתירו", "לך", "חכמים", "משלך", "נתנו", "לך", "שלא", "התירו", "לך", "אלא", "משום", "שבות:"]

abbrev permitted (rabbinicDecree torahLabor : Bool) : Bool := rabbinicDecree && !torahLabor
abbrev fromYourOwn (sagesPermitted : Bool) (labor : Bool) : Bool := !sagesPermitted || !labor

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 1 = ["שמעון"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 5 = ["שלא", "התירו", "לך", "אלא", "משום"]) ∧
    (permitted true false = true ∧ permitted r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (l : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 7 = ["מקום", "שהתירו", "לך", "חכמים", "משלך", "נתנו", "לך"]) ∧
    (fromYourOwn true false = true ∧ fromYourOwn true true = false ∧ fromYourOwn false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.PermittedOnlyFromYourOwn

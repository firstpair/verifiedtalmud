import VerifiedTalmud.Catalog
/-! 61b:10. The first flag marks wool and linen that are combed, spun and woven together, the second Rav Ashi’s reading that any one of these suffices. By his reading it is forbidden in every case. The halakha follows Mar Zutra, so the prohibition by Torah law requires all three. -/
namespace Talmud.CombedSpunOrWoven
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "אשי", "אימר", "או", "שוע", "או", "טווי", "או", "נוז", "והלכתא", "כמר", "זוטרא", "מדאפקינהו", "רחמנא", "בחדא", "לישנא"]

abbrev shatnez (allThree ashiView : Bool) : Bool := allThree || ashiView

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["רב", "אשי"]) else
  if p = «mar-zutra» then decide ((words.drop 12).take 2 = ["כמר", "זוטרא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 0).take 4 = ["מתקיף", "לה", "רב", "אשי"]) ∧
    (shatnez a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 11).take 3 = ["והלכתא", "כמר", "זוטרא"]) ∧
    (shatnez a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CombedSpunOrWoven

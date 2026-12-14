import VerifiedTalmud.Catalog
/-! 109b:9–10. The first flag records that the milk was collected inside the animal, as in the stomach, rather than held in the udder; the second records the first version of Rav’s ruling, which the baraita supports. The stomach is prohibited whichever version is followed. Milk collected in the innards already counts as milk; milk in the udder does not. On the first version of Rav, permission turns on that alone. -/
namespace Talmud.UdderRoastedInItsMilk
open Catalog

def paragraph9 : List String := ["תניא", "כלישנא", "קמא", "דרב", "כחל", "שבשלו", "בחלבו", "מותר", "קבה", "שבשלה", "בחלבה", "אסור"]
def paragraph10 : List String := ["ומה", "הפרש", "בין", "זה", "לזה", "זה", "כנוס", "במעיו", "וזה", "אין", "כנוס", "במעיו"]

def words : List String := paragraph9 ++ paragraph10
abbrev permitted (collected firstVersion : Bool) := !collected && firstVersion

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 1 = ["דרב"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 4).take 4 = ["כחל", "שבשלו", "בחלבו", "מותר"] ∧
     (words.drop 8).take 4 = ["קבה", "שבשלה", "בחלבה", "אסור"]) ∧
    (permitted false true = true ∧ permitted true v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 17).take 7 = ["זה", "כנוס", "במעיו", "וזה", "אין", "כנוס", "במעיו"]) ∧
    (permitted c true = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.UdderRoastedInItsMilk

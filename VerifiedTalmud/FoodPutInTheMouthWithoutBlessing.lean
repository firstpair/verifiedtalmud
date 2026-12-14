import VerifiedTalmud.Catalog
/-! 50b:13–15. Codes: 0 swallow, 1 spit out, 2 move aside and bless. The flags say the food is a liquid and that it would be repulsive to spit out. Rav Yehuda says he moves it aside and blesses. Liquids are swallowed, since nothing else can be done; food that would not become repulsive is spat out; food that would is moved aside. -/
namespace Talmud.FoodPutInTheMouthWithoutBlessing
open Catalog

def paragraph13 : List String := ["א\"ר", "רב", "יהודה", "שכח", "והכניס", "אוכלין", "לתוך", "פיו", "בלא", "ברכה", "מסלקן", "לצד", "א'", "ומברך"]
def paragraph14 : List String := ["תניא", "חדא", "בולען", "ותניא", "אידך", "פולטן", "ותניא", "אידך", "מסלקן"]
def paragraph15 : List String := ["ל\"ק", "הא", "דתניא", "בולען", "במשקין", "והא", "דתניא", "פולטן", "במידי", "דלא", "ממאיס", "והא", "דתניא", "מסלקן", "במידי", "דממאיס"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev action (liquid repulsive : Bool) : Nat := if liquid then 0 else if repulsive then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 3 = ["רב", "יהודה", "שכח"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 3).take 7 = ["שכח", "והכניס", "אוכלין", "לתוך", "פיו", "בלא", "ברכה"]) ∧
    (action false true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 34).take 5 = ["והא", "דתניא", "מסלקן", "במידי", "דממאיס"]) ∧
    (action true r = 0 ∧ action false false = 1 ∧ action false true = 2) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.FoodPutInTheMouthWithoutBlessing

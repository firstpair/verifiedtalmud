import VerifiedTalmud.Catalog
/-! 23b:12. Rav Aḥa and Ravina dispute the general count in the preceding comparison. Model Rava’s distinction that a deposit denial can be repeated without the first oath blocking later counts. A binding general prohibition would preclude fresh oaths on its constituent items. Given three separate operative prohibitions, Rava’s argument rules out the prior general one. -/
namespace Talmud.GeneralOathAndBreadKinds
open Catalog

def words : List String := ["הכא", "מאי"]

def context23bp11 : List String := ["פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אמר", "אפרטי", "מיחייב", "אכללי", "לא", "מיחייב", "וחד", "אמר", "אכללי", "נמי", "מיחייב"]
def context23bp13 : List String := ["אמר", "רבא", "הכי", "השתא", "התם", "מיחייב", "אכללא", "ומיחייב", "אפרטא", "דהא", "אי", "משתבע", "והדר", "משתבע", "מיחייב", "תרתי", "הכא", "אי", "סלקא", "דעתך", "איתא", "בכללא", "אפרטי", "אמאי", "מיחייב", "מושבע", "ועומד", "הוא:"]
def additional (deposit generalAlready : Bool) (items : Nat) :=
  if deposit || !generalAlready then items else 0
def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((context23bp11.drop 2).take 2 = ["רב", "אחא"]) else
  if p = «ravina-(i)» then decide ((context23bp11.drop 4).take 1 = ["ורבינא"]) else
  if p = «rava» then decide ((context23bp13.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (already : Bool) (n : Nat) :
    (inPassage «rav-aha» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["הכא", "מאי"]) ∧
    (((context23bp13.drop 22).take 6 = ["אפרטי", "אמאי", "מיחייב", "מושבע", "ועומד", "הוא:"]) ∧ (additional true already n = n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (already : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["הכא", "מאי"]) ∧
    (((context23bp13.drop 22).take 6 = ["אפרטי", "אמאי", "מיחייב", "מושבע", "ועומד", "הוא:"]) ∧ (additional false already 3 = 3 ↔ already = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases already <;> decide

end Talmud.GeneralOathAndBreadKinds

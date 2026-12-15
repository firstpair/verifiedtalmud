import VerifiedTalmud.Catalog
/-! 46b:5. The first flag marks an affluent householder, the second one with whom people deposit valuables. If either holds, the claimant swears and takes. The flags are as above. If neither holds, he does not take. -/
namespace Talmud.ClaimOfASilverCup
open Catalog

def words : List String := ["אמר", "ליה", "רב", "יימר", "לרב", "אשי", "טענו", "בכסא", "דכספא", "מאי", "חזינא", "אי", "איניש", "דאמיד", "הוא", "או", "איניש", "דמהימן", "הוא", "דמפקדי", "אינשי", "גביה", "משתבע", "ושקיל", "ואי", "לא", "לא:"]

abbrev swearsAndTakes (affluent trustworthy : Bool) : Bool := affluent || trustworthy

def inPassage (p : Person) : Bool :=
  if p = «rav-yeimar» then decide ((words.drop 0).take 4 = ["אמר", "ליה", "רב", "יימר"]) else
  if p = «rav-ashi» then decide ((words.drop 4).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (t a : Bool) :
    (inPassage «rav-yeimar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 11).take 4 = ["אי", "איניש", "דאמיד", "הוא"]) ∧
    (swearsAndTakes true t = true ∧ swearsAndTakes a true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases a <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-yeimar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 22).take 5 = ["משתבע", "ושקיל", "ואי", "לא", "לא:"]) ∧
    (swearsAndTakes false t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ClaimOfASilverCup

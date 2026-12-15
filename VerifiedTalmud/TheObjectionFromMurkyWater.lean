import VerifiedTalmud.Catalog
/-! 18a:15. If enjoyment is the only alternative explanation, murky water removes it. The test concerns inferences about intent. Naḥman bar Yitzḥak begins an answer from an occasional circumstance. Its details continue outside this fragment. Such a circumstance would defeat the inference even for murky water. -/
namespace Talmud.TheObjectionFromMurkyWater
open Catalog

def words : List String := ["הא", "תינח", "מים", "יפים", "מים", "רעים", "מאי", "איכא", "למימר", "אמר", "רב", "נחמן", "בר", "יצחק", "פעמים", "שאדם", "בא"]

abbrev alternative (pleasant otherReason : Bool) := pleasant || otherReason

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 10).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 9 = ["הא", "תינח", "מים", "יפים", "מים", "רעים", "מאי", "איכא", "למימר"]) ∧
    (alternative true false = true ∧ alternative false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 9).take 8 = ["אמר", "רב", "נחמן", "בר", "יצחק", "פעמים", "שאדם", "בא"]) ∧
    (alternative p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheObjectionFromMurkyWater

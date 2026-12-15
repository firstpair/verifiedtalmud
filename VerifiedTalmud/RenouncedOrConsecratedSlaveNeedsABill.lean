import VerifiedTalmud.Catalog
/-! 38b:10. Whether the master renounced ownership of his slave or consecrated him, the slave goes free and requires a bill of manumission. The value 2 stands for freedom with a bill; 0 for no change of status. Only the two acts named, renunciation and consecration; with neither, the slave's status is unchanged. -/
namespace Talmud.RenouncedOrConsecratedSlaveNeedsABill
open Catalog

def words : List String := ["איבעיא", "להו", "צריך", "גט", "שיחרור", "או", "לא", "צריך", "ת\"ש", "דאמר", "רב", "חייא", "בר", "אבין", "אמר", "רב", "אחד", "זה", "ואחד", "זה", "יצא", "לחירות", "וצריך", "גט", "שחרור"]

abbrev outcome (renounced consecrated : Bool) : Nat := if renounced || consecrated then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((words.drop 10).take 4 = ["רב", "חייא", "בר", "אבין"]) else
  if p = «rav» then decide ((words.drop 14).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (r c : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav» = true ∧
     (words.drop 20).take 5 = ["יצא", "לחירות", "וצריך", "גט", "שחרור"]) ∧
    (outcome true c = 2 ∧ outcome r true = 2) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

theorem consequence (r c : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 4 = ["אחד", "זה", "ואחד", "זה"]) ∧
    (outcome r c = 0 → r = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

end Talmud.RenouncedOrConsecratedSlaveNeedsABill

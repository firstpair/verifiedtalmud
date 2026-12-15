import VerifiedTalmud.Catalog
/-! 78a:13–15. The flags mark that the get was given while she was awake and that he then said “here is your get”. Given while asleep, it is no get until he says so. The flags mark that he handed it and that she must take it from the ground. Rava: telling her to take it from the ground does nothing, as giving into her hand is required. -/
namespace Talmud.GetGivenWhileAsleep
open Catalog

def paragraph13 : List String := ["נתן", "בידה", "והיא", "ישנה", "ניעורה", "קוראה", "והרי", "הוא", "גיטה", "אינו", "גט", "עד", "שיאמר", "לה", "הא", "גיטיך:"]
def paragraph14 : List String := ["גמ׳", "כי", "אמר", "לה", "הא", "גיטיך", "מאי", "הוי", "הוה", "ליה", "טלי", "גיטיך", "מעל", "גבי", "קרקע"]
def paragraph15 : List String := ["ואמר", "רבא", "טלי", "גיטיך", "מעל", "גבי", "קרקע", "לא", "אמר", "כלום", "אימא", "ששלפתו", "מאחוריו"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev divorced (givenAwake saysHere : Bool) : Bool := givenAwake || saysHere
abbrev groundTaking (handed fromGround : Bool) : Bool := handed && !fromGround

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 32).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["נתן", "בידה", "והיא", "ישנה", "ניעורה", "קוראה"]) ∧
    (divorced false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 33).take 8 = ["טלי", "גיטיך", "מעל", "גבי", "קרקע", "לא", "אמר", "כלום"]) ∧
    (groundTaking h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.GetGivenWhileAsleep

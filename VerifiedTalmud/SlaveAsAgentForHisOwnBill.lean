import VerifiedTalmud.Catalog
/-! 23b:1–2. The first flag marks one who can receive his own bill, the second the analogy “to her” from a wife. For Rabbi Shimon ben Elazar the slave learns “to her” from a wife, so on that analogy he can appoint an agent. The flags are as before. A wife can receive her bill and so can appoint an agent; a slave cannot receive his own, so without the analogy he cannot appoint one. The Gemara then resolves it by the analogy. -/
namespace Talmud.SlaveAsAgentForHisOwnBill
open Catalog

def paragraph1 : List String := ["לר'", "שמעון", "בן", "אלעזר", "עבד", "כנעני", "מהו", "שיעשה", "שליח", "לקבל", "גיטו", "מיד", "רבו", "כיון", "דגמר", "לה", "לה", "מאשה", "כאשה"]
def paragraph2 : List String := ["או", "דילמא", "אשה", "דאיהי", "מצי", "מקבלת", "גיטה", "שליח", "נמי", "מצי", "משויא", "עבד", "דאיהו", "לא", "מקבל", "גיטיה", "שליח", "נמי", "לא", "מצי", "משוי", "בתר", "דבעיא", "הדר", "פשטא", "לה", "לה", "מאשה", "כאשה"]

def words : List String := paragraph1 ++ paragraph2
abbrev canAppoint (receivesOwnBill analogyToWife : Bool) : Bool := receivesOwnBill || analogyToWife

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 1).take 3 = ["שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 13).take 6 = ["כיון", "דגמר", "לה", "לה", "מאשה", "כאשה"]) ∧
    (canAppoint r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 30).take 10 = ["עבד", "דאיהו", "לא", "מקבל", "גיטיה", "שליח", "נמי", "לא", "מצי", "משוי"]) ∧
    (canAppoint r false = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SlaveAsAgentForHisOwnBill

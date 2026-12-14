import VerifiedTalmud.Catalog
/-! 28a:4–5. The flags record that the defendant already owes an oath and that the plaintiff adds this claim. The flags record that one calls another a slave and that he does so as an oath demanded by the court. The objection reads the baraita without that exception. -/
namespace Talmud.SwearYouAreNotMySlave
open Catalog

def paragraph4 : List String := ["עד", "היכן", "גלגול", "שבועה", "אמר", "רב", "יהודה", "אמר", "רב", "דא\"ל", "הישבע", "לי", "שאין", "עבדי", "אתה"]
def paragraph5 : List String := ["ההוא", "שמותי", "משמתינן", "ליה", "דתניא", "הקורא", "לחבירו", "עבד", "יהא", "בנידוי", "ממזר", "סופג", "את", "הארבעים", "רשע", "יורד", "עמו", "לחייו"]

def words : List String := paragraph4 ++ paragraph5
abbrev rolled (mainOathOwed addedClaim : Bool) := mainOathOwed && addedClaim
abbrev bansSpeaker (callsSlave plaintiffDemandsOath : Bool) := callsSlave && !plaintiffDemandsOath

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 5).take 4 = ["רב", "יהודה", "אמר", "רב"]) else
  false

theorem textualCase (o a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 5 = ["הישבע", "לי", "שאין", "עבדי", "אתה"]) ∧
    (rolled o a = true ↔ o = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases a <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 20).take 5 = ["הקורא", "לחבירו", "עבד", "יהא", "בנידוי"]) ∧
    (bansSpeaker s false = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SwearYouAreNotMySlave

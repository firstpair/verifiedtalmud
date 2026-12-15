import VerifiedTalmud.Catalog
/-! 71b:3–4. The flags mark that both animals are offerings of the same kind and that both are sacred. Then each is offered for its unknown owner; otherwise they graze until blemished. He brings one animal of this kind and one of that kind, each at the price of the finest of the mixed animals, and makes up the excess from his own pocket. Two kinds at the best price b cost b twice. -/
namespace Talmud.IntermingledOfferingsOfOneAndTwoKinds
open Catalog

def paragraph3 : List String := ["קדשים", "בקדשים", "מין", "במינו", "[זה", "יקרב", "לשם", "מי", "שהוא", "וזה]", "יקרב", "לשם", "מי", "שהוא"]
def paragraph4 : List String := ["קדשים", "בקדשים", "מין", "בשאינו", "מינו", "ירעו", "עד", "שיסתאבו", "(וימכרו)", "ויביא", "בדמי", "יפה", "שבהן", "ממין", "זה", "ובדמי", "היפה", "שבהן", "ממין", "זה", "ויפסיד", "המותר", "מביתו"]

def words : List String := paragraph3 ++ paragraph4
abbrev sacrificeEach (sameKind bothSacred : Bool) : Bool := sameKind && bothSacred
abbrev purchaseOutlay (best kinds : Nat) : Nat := best * kinds

theorem textualCase (s b : Bool) :
    ((words.drop 5).take 4 = ["יקרב", "לשם", "מי", "שהוא"]) ∧
    (sacrificeEach s b = true ↔ s = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence (b k : Nat) :
    ((words.drop 23).take 6 = ["ויביא", "בדמי", "יפה", "שבהן", "ממין", "זה"]) ∧
    (k = 2 → purchaseOutlay b k = b + b) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  unfold purchaseOutlay
  omega

end Talmud.IntermingledOfferingsOfOneAndTwoKinds

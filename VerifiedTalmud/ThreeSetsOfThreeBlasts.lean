import VerifiedTalmud.Catalog
/-! 34a:2–4. p counts blasts in a set. There are three sets, three blasts each; with p blasts per set the total is three times p. s counts sets. Three sets of three come to nine blasts; nine in all with three per set means three sets. -/
namespace Talmud.ThreeSetsOfThreeBlasts
open Catalog

def paragraph2 : List String := ["ומנין", "לשלש", "של", "שלש", "שלש", "ת\"ל", "והעברת", "שופר", "תרועה", "שבתון", "זכרון", "תרועה", "יום", "תרועה", "יהיה", "לכם"]
def paragraph3 : List String := ["ומנין", "ליתן", "את", "האמור", "של", "זה", "בזה", "ושל", "זה", "בזה", "ת\"ל", "שביעי", "שביעי", "לגזירה", "שוה"]
def paragraph4 : List String := ["הא", "כיצד", "שלש", "שהן", "תשע", "שיעור", "תקיעה", "כתרועה", "שיעור", "תרועה", "כשלשה", "שברים"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev blasts (sets per : Nat) : Nat := sets * per

theorem textualCase (p : Nat) :
    ((words.drop 0).take 5 = ["ומנין", "לשלש", "של", "שלש", "שלש"]) ∧
    (p = 3 → blasts 3 p = 9) := by
  refine ⟨by decide, ?_⟩
  unfold blasts
  omega

theorem consequence (s : Nat) :
    ((words.drop 31).take 5 = ["הא", "כיצד", "שלש", "שהן", "תשע"]) ∧
    (blasts s 3 = 9 → s = 3) := by
  refine ⟨by decide, ?_⟩
  unfold blasts
  omega

end Talmud.ThreeSetsOfThreeBlasts

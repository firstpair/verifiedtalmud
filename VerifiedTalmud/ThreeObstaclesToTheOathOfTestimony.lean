import VerifiedTalmud.Catalog
/-! 35a:4–6. Assume a demand from the plaintiff. These are necessary tests only. Hearsay defeats the firsthand condition and a relative or disqualified witness defeats eligibility. Contrast a direct demand with a message through a servant or the defendant, holding the remaining facts fixed. -/
namespace Talmud.ThreeObstaclesToTheOathOfTestimony
open Catalog

def paragraph4 : List String := ["עמד", "בבית", "הכנסת", "ואמר", "משביע", "אני", "עליכם", "שאם", "אתם", "יודעין", "לי", "עדות", "שתבואו", "ותעידוני", "הרי", "אלו", "פטורין", "עד", "שיהא", "מתכוין", "להם"]
def paragraph5 : List String := ["אמר", "לשנים", "משביע", "אני", "עליכם", "איש", "פלוני", "ופלוני", "שאם", "אתם", "יודעין", "לי", "עדות", "שתבואו", "ותעידוני", "שבועה", "שאין", "אנו", "יודעין", "לך", "עדות", "והם", "יודעין", "לו", "עדות", "עד", "מפי", "עד", "או", "שהיה", "אחד", "מהן", "קרוב", "או", "פסול", "הרי", "אלו", "פטורין"]
def paragraph6 : List String := ["שלח", "ביד", "עבדו", "או", "שאמר", "להן", "הנתבע", "משביע", "אני", "עליכם", "שאם", "אתם", "יודעין", "לו", "עדות", "שתבואו", "ותעידוהו", "הרי", "אלו", "פטורין", "עד", "שישמעו", "מפי", "התובע:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev passes (directed firsthand eligible claimant : Bool) := directed && firsthand && eligible && claimant

theorem textualCase (f e : Bool) :
    ((words.drop 17).take 4 = ["עד", "שיהא", "מתכוין", "להם"] ∧
     (words.drop 46).take 13 = ["עד", "מפי", "עד", "או", "שהיה", "אחד", "מהן", "קרוב", "או", "פסול", "הרי", "אלו", "פטורין"]) ∧
    (passes true f e true = false ↔ f = false ∨ e = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases e <;> decide

theorem consequence (d f e : Bool) :
    ((words.drop 59).take 7 = ["שלח", "ביד", "עבדו", "או", "שאמר", "להן", "הנתבע"] ∧
     (words.drop 79).take 4 = ["עד", "שישמעו", "מפי", "התובע:"]) ∧
    (passes d f e true ≠ passes d f e false ↔ d = true ∧ f = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases f <;> cases e <;> decide

end Talmud.ThreeObstaclesToTheOathOfTestimony

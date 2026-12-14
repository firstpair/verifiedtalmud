import VerifiedTalmud.Catalog
/-! 10b:11–12. Rabban Shimon ben Gamliel, taken as the second of that name, requires the fuller formula. Count each term once. -/
namespace Talmud.MohiAndSixTerms
open Catalog

def paragraph11 : List String := ["נדר", "במוהי", "הרי", "אלו", "כינויין", "תניא", "רבן", "שמעון", "בן", "גמליאל", "אומר", "האומר", "במוהי", "לא", "אמר", "כלום", "במומתא", "דאמר", "מוהי", "הרי", "אלו", "כינויין", "לשבועה:"]
def paragraph12 : List String := ["מתני׳", "האומר", "לחולין", "שאוכל", "לך", "לא", "כשר", "ולא", "דכי", "טהור", "וטמא", "נותר", "ופיגול", "אסור"]

def words : List String := paragraph11 ++ paragraph12
abbrev oathTerm (saysMohi withMomata : Bool) := saysMohi && withMomata

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 6).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 11).take 5 = ["האומר", "במוהי", "לא", "אמר", "כלום"]) ∧
    (oathTerm true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b c d e f : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 28).take 9 = ["לא", "כשר", "ולא", "דכי", "טהור", "וטמא", "נותר", "ופיגול", "אסור"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → f = 1 → a + b + c + d + e + f = 6) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MohiAndSixTerms

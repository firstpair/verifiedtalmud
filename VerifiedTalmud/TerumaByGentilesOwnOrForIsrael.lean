import VerifiedTalmud.Catalog
/-! 23b:3–4. The first flag marks teruma separated from his own produce, the second that the one separating for an Israelite is himself an Israelite. A gentile separating an Israelite’s produce, even with permission, achieves nothing. As you are Israelites, so your agents must be Israelites. -/
namespace Talmud.TerumaByGentilesOwnOrForIsrael
open Catalog

def paragraph3 : List String := ["והא", "עובד", "כוכבים", "והא", "כותי", "דאיתנהו", "בתורת", "תרומה", "דנפשייהו", "דתנן", "העובד", "כוכבים", "והכותי", "שתרמו", "משלהם", "תרומתם", "תרומה", "ותנן", "עובד", "כוכבים", "שתרם", "של", "ישראל", "אפי'", "ברשות", "אין", "תרומתו", "תרומה"]
def paragraph4 : List String := ["מאי", "טעמא", "לאו", "משום", "דכתיב", "(אתם)", "(במדבר", "יח,", "ג)", "גם", "אתם", "מה", "אתם", "ישראל", "אף", "שלוחכם", "ישראל"]

def words : List String := paragraph3 ++ paragraph4
abbrev terumaValid (ownProduce agentIsIsraelite : Bool) : Bool := ownProduce || agentIsIsraelite

theorem textualCase  :
    ((words.drop 13).take 4 = ["שתרמו", "משלהם", "תרומתם", "תרומה"]) ∧
    (terumaValid true false = true ∧ terumaValid false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 39).take 6 = ["מה", "אתם", "ישראל", "אף", "שלוחכם", "ישראל"]) ∧
    (terumaValid false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TerumaByGentilesOwnOrForIsrael

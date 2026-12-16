import VerifiedTalmud.Catalog
/-! 43a:8. The two ownership alternatives are his own and his fellow’s. Knowledge covers the cult and its accessories. In the stated class of cases lack of knowledge defeats revocation. Compulsion alone does not. -/
namespace Talmud.KnowledgeOwnershipAndCompulsionInRevocation
open Catalog

def words : List String := ["ש\"מ", "תלת", "ש\"מ", "עובד", "כוכבים", "מבטל", "עבודת", "כוכבים", "שלו", "ושל", "חבירו", "וש\"מ", "יודע", "בטיב", "של", "עבודת", "כוכבים", "ומשמשיה", "מבטל", "ושאינו", "יודע", "בטיב", "עבודת", "כוכבים", "ומשמשיה", "אינו", "מבטל", "וש\"מ", "עובד", "כוכבים", "מבטל", "בעל", "כרחו"]

abbrev revoke115 (knows owns willing : Bool) := knows && (owns || !owns) && (willing || !willing)

theorem textualCase (o : Bool) :
    ((words.drop 3).take 8 = ["עובד", "כוכבים", "מבטל", "עבודת", "כוכבים", "שלו", "ושל", "חבירו"] ∧
     (words.drop 12).take 7 = ["יודע", "בטיב", "של", "עבודת", "כוכבים", "ומשמשיה", "מבטל"]) ∧
    (revoke115 true o true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (k o : Bool) :
    ((words.drop 19).take 8 = ["ושאינו", "יודע", "בטיב", "עבודת", "כוכבים", "ומשמשיה", "אינו", "מבטל"] ∧
     (words.drop 28).take 5 = ["עובד", "כוכבים", "מבטל", "בעל", "כרחו"]) ∧
    (revoke115 k o false = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases o <;> decide

end Talmud.KnowledgeOwnershipAndCompulsionInRevocation

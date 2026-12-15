import VerifiedTalmud.Catalog
/-! 39a:4. Treat Rabban Gamliel’s rhetorical comparison as a premise about the claimed reach of knowledge. The interlocutor cannot locate his son but claims knowledge of heaven. Fix acceptance of the comparison. Removing the contradiction does not establish the truth of the claim. -/
namespace Talmud.TheAbsentSonAndKnowledgeOfHeaven
open Catalog

def words : List String := ["א\"ל", "כופר", "לרבן", "גמליאל", "ידענא", "אלהייכו", "מאי", "קא", "עביד", "(והיכן", "יתיב)", "איתנגד", "ואיתנח", "א\"ל", "מאי", "האי", "א\"ל", "בן", "אחד", "יש", "לי", "בכרכי", "הים", "ויש", "לי", "גיעגועים", "עליו", "בעינא", "דמחוית", "ליה", "ניהלי", "אמר", "מי", "ידענא", "היכא", "ניהו", "א\"ל", "דאיכא", "בארעא", "לא", "ידעת", "דאיכא", "בשמיא", "ידעת"]

abbrev consistent (acceptComparison knowsEarth claimsHeaven : Bool) := !(acceptComparison && claimsHeaven && !knowsEarth)

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 2).take 2 = ["לרבן", "גמליאל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 31).take 5 = ["אמר", "מי", "ידענא", "היכא", "ניהו"] ∧
     (words.drop 37).take 7 = ["דאיכא", "בארעא", "לא", "ידעת", "דאיכא", "בשמיא", "ידעת"]) ∧
    (consistent p false true = false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 37).take 7 = ["דאיכא", "בארעא", "לא", "ידעת", "דאיכא", "בשמיא", "ידעת"]) ∧
    (consistent true e true = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheAbsentSonAndKnowledgeOfHeaven

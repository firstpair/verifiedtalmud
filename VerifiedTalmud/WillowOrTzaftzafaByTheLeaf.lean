import VerifiedTalmud.Catalog
/-! 34a:6–7. The flags mark a red stem, a smooth leaf edge and a saw-toothed edge. A willow has a red stem and smooth edge; a sickle-like edge is still fit, a saw-like one is not, and Abaye places that baraita in the hilfa gila. Abaye concludes it is, though it bears a qualifying name. The flag marks a smooth edge; a sickle-like edge without saw teeth also passes. -/
namespace Talmud.WillowOrTzaftzafaByTheLeaf
open Catalog

def paragraph6 : List String := ["ת\"ר", "אי", "זהו", "ערבה", "ואיזהו", "צפצפה", "ערבה", "קנה", "שלה", "אדום", "ועלה", "שלה", "משוך", "ופיה", "חלק", "צפצפה", "קנה", "שלה", "לבן", "ועלה", "שלה", "עגול", "ופיה", "דומה", "למגל", "והא", "תניא", "דומה", "למגל", "כשר", "דומה", "למסר", "פסול", "אמר", "אביי", "כי", "תניא", "ההיא", "בחילפא", "גילא"]
def paragraph7 : List String := ["אמר", "אביי", "שמע", "מינה", "האי", "חילפא", "גילא", "כשר", "להושענא", "פשיטא", "מהו", "דתימא", "הואיל", "ואית", "ליה", "שם", "לווי", "לא", "נתכשר", "קמ\"ל"]

def words : List String := paragraph6 ++ paragraph7
abbrev fitWillow (redStem smoothEdge sawEdge : Bool) := redStem && (smoothEdge || !sawEdge)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 34).take 1 = ["אביי"]) else
  false

theorem textualCase (m s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 9 = ["ערבה", "קנה", "שלה", "אדום", "ועלה", "שלה", "משוך", "ופיה", "חלק"]) ∧
    (fitWillow true true s = true ∧ fitWillow false m s = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

theorem consequence (m : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 44).take 5 = ["האי", "חילפא", "גילא", "כשר", "להושענא"]) ∧
    (fitWillow true m false = true ∧ fitWillow true false true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WillowOrTzaftzafaByTheLeaf

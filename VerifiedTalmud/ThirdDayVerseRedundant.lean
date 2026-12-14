import VerifiedTalmud.Catalog
/-! 28a:19. A true flag means the same rule was already stated elsewhere. The teaching Abaye reports treats the later verse as free for another derivation. -/
namespace Talmud.ThirdDayVerseRedundant
open Catalog

def words : List String := ["אלא", "אמר", "אביי", "כי", "אתא", "רב", "יצחק", "בר", "אבדימי", "[אמר", "רב]", "סמיך", "אדתני", "תנא", "כשהוא", "אומר", "שלישי", "בפרשת", "קדושים", "תהיו", "שאין", "ת\"ל", "שהרי", "כבר", "נאמר", "(ויקרא", "ז,", "יח)", "ואם", "האכל", "יאכל", "מבשר", "זבח", "השלמים", "ביום", "השלישי"]

abbrev needed (alreadyStated : Bool) := !alreadyStated

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 6).take 3 = ["יצחק", "בר", "אבדימי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 22).take 3 = ["שהרי", "כבר", "נאמר"]) ∧
    (needed s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 14).take 6 = ["כשהוא", "אומר", "שלישי", "בפרשת", "קדושים", "תהיו"]) ∧
    (needed a ≠ needed b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ThirdDayVerseRedundant

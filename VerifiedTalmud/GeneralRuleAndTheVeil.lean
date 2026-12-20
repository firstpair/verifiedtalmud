import VerifiedTalmud.Catalog
/-! 24a:10. Compare the proposed gift-only test with the inclusion of removal at the outer altar, holding all other requirements fixed. On the answer’s two-location comparison apply the gift requirement within the veil only. Leave the later question about the sanctuary itself open. -/
namespace Talmud.GeneralRuleAndTheVeil
open Catalog

def words : List String := ["ואימא", "לכל", "דבר", "המזבח", "כלל", "עבודת", "מתנה", "פרט", "כלל", "ופרט", "אין", "בכלל", "אלא", "מה", "שבפרט", "עבודת", "מתנה", "אין", "עבודת", "סילוק", "לא", "אמר", "קרא"]
def context24ap9 : List String := ["ולוי", "נפקא", "ליה", "מדבר", "וכל", "דבר", "ורב", "דבר", "וכל", "דבר", "לא", "דריש"]
def context24bp1 : List String := ["ולמבית", "לפרוכת", "ועבדתם", "אל", "מבית", "לפרוכת", "הוא", "דעבודת", "מתנה", "ולא", "עבודת", "סילוק", "הא", "בחוץ", "אפילו", "עבודת", "סילוק"]


def covered (inside gift : Bool) := gift || !inside

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((context24ap9.drop 0).take 3 = ["ולוי", "נפקא", "ליה"]) else
  false

theorem proposedRestriction (inside gift : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 8).take 7 = ["כלל", "ופרט", "אין", "בכלל", "אלא", "מה", "שבפרט"]) ∧
    (covered inside gift ≠ gift ↔ inside = false ∧ gift = false) := by
  refine ⟨by decide, ?_⟩
  cases inside <;> cases gift <;> decide

theorem location (gift : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     (context24bp1.drop 0).take 3 = ["ולמבית", "לפרוכת", "ועבדתם"] ∧
     (context24bp1.drop 12).take 5 = ["הא", "בחוץ", "אפילו", "עבודת", "סילוק"] ∧
     (words.drop 15).take 6 = ["עבודת", "מתנה", "אין", "עבודת", "סילוק", "לא"]) ∧
    (covered true gift ≠ covered false gift ↔ gift = false) := by
  refine ⟨by decide, ?_⟩
  cases gift <;> decide

end Talmud.GeneralRuleAndTheVeil

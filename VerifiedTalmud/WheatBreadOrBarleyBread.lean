import VerifiedTalmud.Catalog
/-! 26a:20–21. The first flag marks forgetting the oath, the second remembering the object; forgetting the oath while remembering the object is easy to find, but not the reverse. The first flag marks that the object was forgotten, the second that the oath was remembered; once the object is forgotten, the West says, that is itself a lapse of the oath. -/
namespace Talmud.WheatBreadOrBarleyBread
open Catalog

def paragraph20 : List String := ["מחכו", "עלי'", "במערבא", "בשלמא", "שבועה", "משכחת", "לה", "בלא", "חפץ", "כגון", "דאמר", "שבועה", "שלא", "אוכל", "פת", "חטין", "וכסבור", "שאוכל", "קאמר", "דשבועתיה", "אינשי", "חפצא", "דכיר", "אלא", "חפץ", "בלא", "שבועה", "ה\"ד"]
def paragraph21 : List String := ["כגון", "דאמר", "שבועה", "שלא", "אוכל", "פת", "חטין", "וכסבור", "של", "שעורים", "קאמר", "דשבועתיה", "דכיר", "ליה", "חפצא", "אינשי", "כיון", "דחפצא", "אינשי", "להו", "היינו", "העלם", "שבועה"]

def words : List String := paragraph20 ++ paragraph21
abbrev objectForgotten (thoughtBarley rememberedOath : Bool) := thoughtBarley && rememberedOath
abbrev countsAsOathLapse (objectForgot : Bool) (oathRemembered : Bool) : Bool := objectForgot || !oathRemembered

theorem textualCase (r : Bool) :
    ((words.drop 3).take 6 = ["בשלמא", "שבועה", "משכחת", "לה", "בלא", "חפץ"]) ∧
    (objectForgotten false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (o : Bool) :
    ((words.drop 44).take 7 = ["כיון", "דחפצא", "אינשי", "להו", "היינו", "העלם", "שבועה"]) ∧
    (countsAsOathLapse true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.WheatBreadOrBarleyBread

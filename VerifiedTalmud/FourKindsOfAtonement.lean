import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 86a:7–8. The first flag marks a violation of a positive mitzva only, the second that he repented. He is forgiven before he moves from his place, as “Return, you backsliding children” says. The first flag marks desecration of God’s name, the second death. For him repentance, Yom Kippur and suffering only suspend the punishment, and death completes the atonement; for other sins it is not needed. -/
namespace Talmud.FourKindsOfAtonement
open Catalog

def paragraph7 : List String := ["עבר", "על", "עשה", "ושב", "אינו", "זז", "משם", "עד", "שמוחלין", "לו", "שנאמר", "(ירמיהו", "ג,", "יד)", "שובו", "בנים", "שובבים", "עבר", "על", "לא", "תעשה", "ועשה", "תשובה", "תשובה", "תולה", "ויוה\"כ", "מכפר", "שנאמר", "(ויקרא", "טז,", "ל)", "כי", "ביום", "הזה", "יכפר", "עליכם", "מכל", "חטאתיכם", "עבר", "על", "כריתות", "ומיתות", "בית", "דין", "ועשה", "תשובה", "תשובה", "ויוה\"כ", "תולין", "ויסורין", "ממרקין", "שנאמר", "(תהלים", "פט,", "לג)", "ופקדתי", "בשבט", "פשעם", "ובנגעים", "עונם"]
def paragraph8 : List String := ["אבל", "מי", "שיש", "חילול", "השם", "בידו", "אין", "לו", "כח", "בתשובה", "לתלות", "ולא", "ביוה\"כ", "לכפר", "ולא", "ביסורין", "למרק", "אלא", "כולן", "תולין", "ומיתה", "ממרקת", "שנאמר", "(ישעיהו", "כב,", "יד)", "ונגלה", "באזני", "ה'", "צבאות", "אם", "יכופר", "העון", "הזה", "לכם", "עד", "תמותון"]

def words : List String := paragraph7 ++ paragraph8
abbrev forgivenAtOnce (positiveOnly repented : Bool) : Bool := positiveOnly && repented
abbrev completedBy (desecration death : Bool) : Bool := !desecration || death


def participant (p : Person) : Bool :=
  if p = «jeremiah» then decide ((paragraph7.drop 11).take 1 = ["(ירמיהו"]) else
  if p = «isaiah» then decide ((paragraph8.drop 23).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (r : Bool) :
    (participant «jeremiah» = true ∧
     participant «isaiah» = true) ∧
    (((words.drop 0).take 10 = ["עבר", "על", "עשה", "ושב", "אינו", "זז", "משם", "עד", "שמוחלין", "לו"]) ∧
    (forgivenAtOnce true r = r ∧ forgivenAtOnce false r = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (d : Bool) :
    (participant «jeremiah» = true ∧
     participant «isaiah» = true) ∧
    (((words.drop 78).take 4 = ["כולן", "תולין", "ומיתה", "ממרקת"]) ∧
    (completedBy true d = d ∧ completedBy false d = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FourKindsOfAtonement

import VerifiedTalmud.Catalog
/-! 38b:3. Two: Ruth the Moabite and Naamah the Ammonite. The first flag marks that she was righteous, the second that she was fit for good to come from her. If so, all the more she should have lived. -/
namespace Talmud.TwoFledglingsAndTheTeachersDaughter
open Catalog

def words : List String := ["והלא", "דברים", "ק\"ו", "ומה", "בשביל", "שתי", "פרידות", "טובות", "חס", "הקב\"ה", "על", "ב'", "אומות", "גדולות", "ולא", "החריבן", "בתו", "של", "רבי", "אם", "כשרה", "היא", "וראויה", "היא", "לצאת", "ממנה", "דבר", "טוב", "על", "אחת", "כמה", "וכמה", "דהוה", "חיה"]

abbrev fledglings : Nat := 2
abbrev deservesLife (righteous worthy : Bool) : Bool := righteous && worthy

theorem textualCase (n : Nat) :
    ((words.drop 4).take 4 = ["בשביל", "שתי", "פרידות", "טובות"]) ∧
    (n = fledglings → n = 2) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  rfl

theorem consequence (w : Bool) :
    ((words.drop 19).take 5 = ["אם", "כשרה", "היא", "וראויה", "היא"]) ∧
    (deservesLife true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TwoFledglingsAndTheTeachersDaughter

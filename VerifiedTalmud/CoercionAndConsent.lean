import VerifiedTalmud.Catalog
/-! 48a:4–5. If compulsion produces consent, a lawful compulsion should be valid whoever applies it. By Torah law it is valid; the Sages invalidated it so that a woman should not use gentiles to free herself. -/
namespace Talmud.CoercionAndConsent
open Catalog

def paragraph4 : List String := ["מותיב", "רב", "יהודה", "גט", "המעושה", "בישראל", "כשר", "ובעכו\"ם", "פסול", "ובעכו\"ם", "חובטין", "אותו", "ואומרין", "לו", "עשה", "מה", "שישראל", "אומר", "לך", "ואמאי", "התם", "נמי", "נימא", "אגב", "אונסיה", "גמר", "ומגרש"]
def paragraph5 : List String := ["הא", "איתמר", "עלה", "אמר", "רב", "משרשיא", "דבר", "תורה", "אפילו", "בעכו\"ם", "כשר", "ומה", "טעם", "אמרו", "בעכו\"ם", "פסול", "כדי", "שלא", "תהא", "כל", "אחת", "ואחת", "הולכת", "ותולה", "עצמה", "ביד", "עכו\"ם", "ומפקעת", "עצמה", "מיד", "בעלה"]

def words : List String := paragraph4 ++ paragraph5
abbrev validByTorah (accordingToLaw : Bool) := accordingToLaw
abbrev rabbinicallyValid (byGentiles : Bool) := !byGentiles

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav-mesharshiya» then decide ((words.drop 32).take 1 = ["משרשיא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 19).take 8 = ["ואמאי", "התם", "נמי", "נימא", "אגב", "אונסיה", "גמר", "ומגרש"]) ∧
    (validByTorah true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 38).take 3 = ["ומה", "טעם", "אמרו"]) ∧
    (rabbinicallyValid g = false ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.CoercionAndConsent

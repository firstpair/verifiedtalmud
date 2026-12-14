import VerifiedTalmud.Catalog
/-! 25b:1–2. The flags mark a vow resting on a belief and that the belief was true. When it turns out that she did not hit the son or steal, the vow is one of error and is void. The flags mark his father or brother and Beit Shammai’s view. Both houses permit the relatives; Beit Shammai forbid the others; Beit Hillel permit them all. Beit Shammai and Beit Hillel have no catalog entry. -/
namespace Talmud.VowsOfErrorAndFigEaters
open Catalog

def paragraph1 : List String := ["מתני׳", "נדרי", "שגגות", "אם", "אכלתי", "ואם", "שתיתי", "ונזכר", "שאכל", "ושתה", "שאני", "אוכל", "ושאני", "שותה", "ושכח", "ואכל", "ושתה", "אמר", "קונם", "אשתי", "נהנית", "לי", "שגנבה", "את", "כיסי", "ושהכתה", "את", "בני", "ונודע", "שלא", "הכתו", "ונודע", "שלא", "גנבה"]
def paragraph2 : List String := ["ראה", "אותן", "אוכלין", "תאנים", "ואמר", "הרי", "עליכם", "קרבן", "ונמצאו", "אביו", "ואחיו", "והיו", "עמהן", "אחרים", "בית", "שמאי", "אומרים", "הן", "מותרים", "ומה", "שעמהם", "אסורים", "ובית", "הלל", "אומרים", "אלו", "ואלו", "מותרין:"]

def words : List String := paragraph1 ++ paragraph2
abbrev othersPermitted (relative shammaiView : Bool) := relative || !shammaiView
abbrev vowBinding (restsOnBelief beliefTrue : Bool) := !restsOnBelief || beliefTrue

theorem textualCase (b : Bool) :
    ((words.drop 28).take 3 = ["ונודע", "שלא", "הכתו"]) ∧
    (vowBinding true false = false ∧ vowBinding true true = true ∧ vowBinding false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Bool) :
    ((words.drop 56).take 5 = ["ובית", "הלל", "אומרים", "אלו", "ואלו"]) ∧
    (othersPermitted true s = true ∧ othersPermitted false true = false ∧ othersPermitted false false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.VowsOfErrorAndFigEaters

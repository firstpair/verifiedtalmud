import VerifiedTalmud.Catalog
/-! 9b:12–13. The first flag marks Beit Shammai’s view, the second that he moved them before the Festival. Beit Hillel let him designate them by speech alone. Here Beit Shammai are stringent about Festival joy, elsewhere lenient; Rabbi Yoḥanan resolves the contradiction by reversing the attributions. Without designation Beit Shammai forbid. -/
namespace Talmud.BeitShammaiOnTakingDoves
open Catalog

def paragraph12 : List String := ["אלא", "אי", "קשיא", "הא", "קשיא", "בית", "שמאי", "אומרים", "לא", "יטול", "אלא", "אם", "כן", "נענע", "מבעוד", "יום", "וב\"ה", "אומרים", "עומד", "ואומר", "זה", "וזה", "אני", "נוטל"]
def paragraph13 : List String := ["אלמא", "גבי", "שמחת", "יו\"ט", "ב\"ש", "לחומרא", "וב\"ה", "לקולא", "ורמינהי", "השוחט", "חיה", "ועוף", "ביו\"ט", "אמר", "רבי", "יוחנן", "מוחלפת", "השיטה"]

def words : List String := paragraph12 ++ paragraph13
abbrev mayTake (shammai designated : Bool) : Bool := !shammai || designated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 39).take 1 = ["יוחנן"]) else
  false

theorem textualCase (s d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 11 = ["בית", "שמאי", "אומרים", "לא", "יטול", "אלא", "אם", "כן", "נענע", "מבעוד", "יום"]) ∧
    (mayTake s d = true ↔ s = false ∨ d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 37).take 5 = ["אמר", "רבי", "יוחנן", "מוחלפת", "השיטה"]) ∧
    (mayTake true false = false ∧ mayTake false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeitShammaiOnTakingDoves

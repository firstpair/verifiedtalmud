import VerifiedTalmud.Catalog
/-! 41b:10–11. Their ship entered port only after dark, so they feared they had come from beyond the Shabbat limit. The first flag says they were within the limit before dark, the second that they arrived after dark. Rabban Gamliel of the voyage with Rabbi Akiva is Rabban Gamliel of Yavneh. He had been watching and they were already within the limit before dark, so they may alight. -/
namespace Talmud.GamlielShipWithinLimit
open Catalog

def paragraph10 : List String := ["פעם", "אחת", "לא", "נכנסו", "לנמל", "עד", "שחשיכה", "אמרו", "לו", "לרבן", "גמליאל", "מה", "אנו", "לירד"]
def paragraph11 : List String := ["אמר", "להם", "מותרים", "אתם", "שכבר", "הייתי", "מסתכל", "והיינו", "בתוך", "התחום", "עד", "שלא", "חשיכה:"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayAlight (withinLimitBeforeDark arrivedAfterDark : Bool) : Bool := withinLimitBeforeDark || !arrivedAfterDark

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 9).take 3 = ["לרבן", "גמליאל", "מה"]) else
  false

theorem textualCase  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 2).take 5 = ["לא", "נכנסו", "לנמל", "עד", "שחשיכה"]) ∧
    (mayAlight false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 18).take 8 = ["שכבר", "הייתי", "מסתכל", "והיינו", "בתוך", "התחום", "עד", "שלא"]) ∧
    (mayAlight true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.GamlielShipWithinLimit

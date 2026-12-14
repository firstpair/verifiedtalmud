import VerifiedTalmud.Catalog
/-! 15b:17–18. The first flag marks that the danger is still there; the second, that the case was taken to Eretz Yisrael and paid. Either way the ban lasts until the danger is removed. The flags mark a vicious dog and a shaky ladder kept in the house. -/
namespace Talmud.VicousDogAndShakyLadder
open Catalog

def paragraph17 : List String := ["ובין", "כך", "ובין", "כך", "משמתינן", "ליה", "עד", "דמסלק", "הזיקא"]
def paragraph18 : List String := ["מדרבי", "נתן", "דתניא", "רבי", "נתן", "אומר", "מניין", "שלא", "יגדל", "אדם", "כלב", "רע", "בתוך", "ביתו", "ואל", "יעמיד", "סולם", "רעוע", "בתוך", "ביתו", "ת\"ל", "(דברים", "כב,", "ח)", "לא", "תשים", "דמים", "בביתך"]

def words : List String := paragraph17 ++ paragraph18
abbrev excommunicated (dangerKept paidInIsrael : Bool) : Bool := dangerKept || (paidInIsrael && dangerKept)
abbrev violates (viciousDog shakyLadder : Bool) : Bool := viciousDog || shakyLadder

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 10).take 1 = ["נתן"]) else
  false

theorem textualCase (d p : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 0).take 9 = ["ובין", "כך", "ובין", "כך", "משמתינן", "ליה", "עד", "דמסלק", "הזיקא"]) ∧
    (excommunicated d p = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

theorem consequence (d l : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 16).take 7 = ["שלא", "יגדל", "אדם", "כלב", "רע", "בתוך", "ביתו"]) ∧
    (violates d l = false ↔ (d = false ∧ l = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases l <;> decide

end Talmud.VicousDogAndShakyLadder

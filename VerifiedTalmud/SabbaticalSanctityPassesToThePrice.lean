import VerifiedTalmud.Catalog
/-! 58a:10–11. Unlike consecrated property, Sabbatical produce transfers its sanctity to its price and stays sacred itself: “it shall be” in its state. The first flag marks the original produce. Produce buys meat, meat buys fish, fish buys wine, wine buys oil: each new item takes on the sanctity and the previous one goes out. The chain has five links. -/
namespace Talmud.SabbaticalSanctityPassesToThePrice
open Catalog

def paragraph10 : List String := ["אי", "מה", "קודש", "תופס", "את", "דמיו", "ויוצא", "לחולין", "אף", "שביעית", "תופסת", "דמיה", "ויוצאה", "לחולין", "תלמוד", "לומר", "תהיה", "בהוייתה", "תהא"]
def paragraph11 : List String := ["כיצד", "לקח", "בפירות", "שביעית", "בשר", "אלו", "ואלו", "מתבערים", "בשביעית", "בבשר", "דגים", "יצא", "בשר", "נכנסו", "דגים", "בדגים", "יין", "יצאו", "דגים", "נכנס", "יין", "ביין", "שמן", "יצא", "יין", "נכנס", "שמן", "הא", "כיצד", "אחרון", "אחרון", "נתפס", "בשביעית", "ופירי", "עצמו", "אסור"]

def words : List String := paragraph10 ++ paragraph11
abbrev chain : List String := ["produce","meat","fish","wine","oil"]
abbrev stillSabbatical (original : Bool) (exchanged : Bool) : Bool := original || exchanged

theorem textualCase (o e : Bool) :
    ((words.drop 14).take 5 = ["תלמוד", "לומר", "תהיה", "בהוייתה", "תהא"]) ∧
    (stillSabbatical true e = true ∧ stillSabbatical o true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases e <;> decide

theorem consequence  :
    ((words.drop 28).take 8 = ["בבשר", "דגים", "יצא", "בשר", "נכנסו", "דגים", "בדגים", "יין"]) ∧
    (chain.length = 5 ∧ chain.getLast? = some "oil") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SabbaticalSanctityPassesToThePrice

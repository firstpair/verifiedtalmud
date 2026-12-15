import VerifiedTalmud.Catalog
/-! 91a:17. The flag marks judgment of body and soul together, the number counts the parts. Judged apart, each of the two can blame the other and escape judgment. He begins a parable of a king’s orchard: the king judges the two together, and then neither can excuse itself. Rabbi is Rabbi Yehuda HaNasi. -/
namespace Talmud.BodySoulAndTheOrchard
open Catalog

def words : List String := ["אמר", "ליה", "אנטונינוס", "לרבי", "גוף", "ונשמה", "יכולין", "לפטור", "עצמן", "מן", "הדין", "כיצד", "גוף", "אומר", "נשמה", "חטאת", "שמיום", "שפירשה", "ממני", "הריני", "מוטל", "כאבן", "דומם", "בקבר", "ונשמה", "אומרת", "גוף", "חטא", "שמיום", "שפירשתי", "ממנו", "הריני", "פורחת", "באויר", "כצפור", "אמר", "ליה", "אמשול", "לך", "משל", "למה", "הדבר", "דומה", "למלך", "בשר", "ודם", "שהיה", "לו", "פרדס", "נאה", "והיה", "בו"]

abbrev canExcuse (judgedTogether : Bool) (parts : Nat) : Bool := !judgedTogether && parts == 2

def inPassage (p : Person) : Bool :=
  if p = «antoninus1» then decide ((words.drop 2).take 1 = ["אנטונינוס"]) else
  if p = «rabi» then decide ((words.drop 3).take 1 = ["לרבי"]) else
  false

theorem textualCase  :
    (inPassage «antoninus1» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 4).take 7 = ["גוף", "ונשמה", "יכולין", "לפטור", "עצמן", "מן", "הדין"]) ∧
    (canExcuse false 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «antoninus1» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 37).take 3 = ["אמשול", "לך", "משל"]) ∧
    (canExcuse true 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BodySoulAndTheOrchard

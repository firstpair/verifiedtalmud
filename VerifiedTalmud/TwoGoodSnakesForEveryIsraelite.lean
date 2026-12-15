import VerifiedTalmud.Catalog
/-! 59b:21. Rabbi Shimon ben Menasya (ר״ש בן מנסיא): had the snake not been cursed, each Israelite would have had two good snakes. One sent north and one south to bring gems and pearls; after the curse there are none. -/
namespace Talmud.TwoGoodSnakesForEveryIsraelite
open Catalog

def words : List String := ["דתניא", "ר\"ש", "בן", "מנסיא", "אומר", "חבל", "על", "שמש", "גדול", "שאבד", "מן", "העולם", "שאלמלא", "(לא)", "נתקלל", "נחש", "כל", "אחד", "ואחד", "מישראל", "היו", "מזדמנין", "לו", "שני", "נחשים", "טובים", "אחד", "משגרו", "לצפון", "ואחד", "משגרו", "לדרום", "להביא", "לו", "סנדלבונים", "טובים", "ואבנים", "טובות", "ומרגליות", "ולא", "עוד", "אלא", "שמפשילין", "רצועה", "תחת", "זנבו", "ומוציא", "בה", "עפר", "לגנתו", "ולחורבתו"]

abbrev servingSnakes (cursed : Bool) (people : Nat) : Nat := if cursed then 0 else 2 * people

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-menasya» then decide ((words.drop 1).take 3 = ["ר\"ש", "בן", "מנסיא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 16).take 10 = ["כל", "אחד", "ואחד", "מישראל", "היו", "מזדמנין", "לו", "שני", "נחשים", "טובים"]) ∧
    (servingSnakes false 1 = 2 ∧ servingSnakes false 3 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 26).take 6 = ["אחד", "משגרו", "לצפון", "ואחד", "משגרו", "לדרום"]) ∧
    (servingSnakes true 1 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoGoodSnakesForEveryIsraelite

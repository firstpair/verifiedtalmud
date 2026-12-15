import VerifiedTalmud.Catalog
/-! 73a:9–10. The flags mark a betrothed young woman, that she says to leave him so he does not kill her, and Rabbi Yehuda’s view. The pursuer of a betrothed young woman may be stopped with his life. Even if she says to let him be, lest he kill her, Rabbi Yehuda forbids saving her at the cost of his life. Rabbi Yehuda is Rabbi Yehuda bar Ilai. -/
namespace Talmud.SaveTheBetrothedYoungWoman
open Catalog

def paragraph9 : List String := ["תנו", "רבנן", "אחד", "הרודף", "אחר", "חבירו", "להרגו", "ואחר", "הזכר", "ואחר", "נערה", "המאורסה", "ואחר", "חייבי", "מיתות", "ב\"ד", "ואחר", "חייבי", "כריתות", "מצילין", "אותן", "בנפשו", "אלמנה", "לכהן", "גדול", "גרושה", "וחלוצה", "לכהן", "הדיוט", "אין", "מצילין", "אותן", "בנפשו"]
def paragraph10 : List String := ["נעבדה", "בה", "עבירה", "אין", "מצילין", "אותה", "בנפשו", "יש", "לה", "מושיע", "אין", "מצילין", "אותה", "בנפשו", "רבי", "יהודה", "אומר", "אף", "האומרת", "הניחו", "לו", "שלא", "יהרגנה"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayKillPursuer (betrothed sheSaysLeaveHim : Bool) (yehuda : Bool) : Bool := betrothed && !(yehuda && sheSaysLeaveHim)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 48).take 1 = ["יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 3 = ["ואחר", "נערה", "המאורסה"]) ∧
    (mayKillPursuer true false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 47).take 9 = ["רבי", "יהודה", "אומר", "אף", "האומרת", "הניחו", "לו", "שלא", "יהרגנה"]) ∧
    (mayKillPursuer true true true = false ∧ mayKillPursuer true true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SaveTheBetrothedYoungWoman

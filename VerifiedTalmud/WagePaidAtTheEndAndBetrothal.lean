import VerifiedTalmud.Catalog
/-! 63a:10–11. The first flag marks that the work is worth a peruta, the second a separate peruta given; the baraita betroths by the work alone. The first flag marks the view that a wage falls due only at the end, the second work worth a peruta. On that view the wage is not a prior loan, so the work betroths; the mishna holds otherwise. -/
namespace Talmud.WagePaidAtTheEndAndBetrothal
open Catalog

def paragraph10 : List String := ["ועוד", "תניא", "שב", "עמי", "בצוותא", "ואקדש", "לך", "שחוק", "לפני", "רקוד", "לפני", "עשה", "כדימוס", "הזה", "שמין", "אם", "יש", "בו", "שוה", "פרוטה", "מקודשת", "ואם", "לאו", "אינה", "מקודשת", "וכי", "תימא", "ה\"נ", "בדיהב", "לה", "שוה", "פרוטה", "והא", "שמין", "אותו", "קאמר", "תיובתא", "דריש", "לקיש"]
def paragraph11 : List String := ["אמר", "לך", "ריש", "לקיש", "האי", "תנא", "ברא", "סבר", "אינה", "לשכירות", "אלא", "לבסוף", "ותנא", "דידן", "סבר", "ישנה", "לשכירות", "מתחילה", "ועד", "סוף"]

def words : List String := paragraph10 ++ paragraph11
abbrev betrothedByWork (wageWorthPeruta gavePeruta : Bool) := wageWorthPeruta || gavePeruta
abbrev workAloneBetroths (wageOnlyAtEnd worthPeruta : Bool) := wageOnlyAtEnd && worthPeruta

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 39).take 4 = ["אמר", "לך", "ריש", "לקיש"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 14).take 7 = ["שמין", "אם", "יש", "בו", "שוה", "פרוטה", "מקודשת"]) ∧
    (betrothedByWork w false = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 47).take 4 = ["אינה", "לשכירות", "אלא", "לבסוף"]) ∧
    (workAloneBetroths true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WagePaidAtTheEndAndBetrothal

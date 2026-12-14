import VerifiedTalmud.Catalog
/-! 27a:9–10. A true flag marks a besieging force of another kingdom. The flag marks watches posted within sight of each other. Rabbi Levi’s chain, dog and geese are a further safeguard not modeled here. -/
namespace Talmud.SiegeKingdomDistinction
open Catalog

def paragraph9 : List String := ["אמר", "רב", "מרי", "לבעול", "יש", "פנאי", "לנסך", "אין", "פנאי", "רבי", "יצחק", "בר", "אלעזר", "משמיה", "דחזקיה", "אמר", "כאן", "בכרכום", "של", "אותה", "מלכות", "כאן", "בכרכום", "של", "מלכות", "אחרת"]
def paragraph10 : List String := ["של", "אותה", "מלכות", "נמי", "אי", "אפשר", "דלא", "ערק", "חד", "מינייהו", "אמר", "רב", "יהודה", "אמר", "שמואל", "כשמשמרות", "רואות", "זו", "את", "זו", "אי", "אפשר", "דלא", "ניימא", "פורתא", "אמר", "רבי", "לוי", "כגון", "דמהדר", "לה", "למתא", "שושילתא", "וכלבא", "וגווזא", "ואווזא"]

def words : List String := paragraph9 ++ paragraph10
abbrev disqualified (foreign : Bool) := foreign
abbrev canEscape (inSight : Bool) := !inSight

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-elazar» then decide ((words.drop 10).take 3 = ["יצחק", "בר", "אלעזר"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 14).take 1 = ["דחזקיה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 37).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 40).take 1 = ["שמואל"]) else
  if p = «rabbi-levi» then decide ((words.drop 53).take 1 = ["לוי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yitzhak-b-elazar» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 16).take 10 = ["כאן", "בכרכום", "של", "אותה", "מלכות", "כאן", "בכרכום", "של", "מלכות", "אחרת"]) ∧
    (disqualified f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yitzhak-b-elazar» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 41).take 5 = ["כשמשמרות", "רואות", "זו", "את", "זו"]) ∧
    (canEscape g = false ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.SiegeKingdomDistinction

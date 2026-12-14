import VerifiedTalmud.Catalog
/-! 106a:8–9. Count the blessings. At night kiddush adds the sanctification of the day to the blessing over wine; by day Rav Yehuda has only the blessing over wine (abbreviated in the text), which the people of Meḥoza called the great kiddush. The first flag marks that he lingered after that blessing, the second that the old man drank. When he saw the old man bend and drink he knew the blessing over wine was the whole great kiddush and went no further. -/
namespace Talmud.GreatKiddushOfMehoza
open Catalog

def paragraph8 : List String := ["ביום", "מאי", "מברך", "אמר", "רב", "יהודה", "בפה\"ג", "רב", "אשי", "איקלע", "למחוזא", "אמרו", "ליה", "ליקדיש", "לן", "מר", "קידושא", "רבה", "הבו", "ליה"]
def paragraph9 : List String := ["סבר", "מאי", "ניהו", "קידושא", "רבה", "אמר", "מכדי", "כל", "הברכות", "כולן", "בפה\"ג", "אמרי", "ברישא", "אמר", "בפה\"ג", "ואגיד", "ביה", "חזייה", "לההוא", "סבא", "דגחין", "ושתי", "קרי", "אנפשיה", "(קהלת", "ב,", "יד)", "החכם", "עיניו", "בראשו"]

def words : List String := paragraph8 ++ paragraph9
abbrev kiddushBlessings (atNight overWine : Bool) : Nat := (if overWine then 1 else 0) + (if atNight then 1 else 0)
abbrev continuesBlessing (lingered elderDrank : Bool) := lingered && !elderDrank

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav-ashi» then decide ((words.drop 7).take 3 = ["רב", "אשי", "איקלע"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 13).take 5 = ["ליקדיש", "לן", "מר", "קידושא", "רבה"]) ∧
    (kiddushBlessings false true = 1 ∧ kiddushBlessings true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 47).take 3 = ["החכם", "עיניו", "בראשו"]) ∧
    (continuesBlessing true true = false ∧ continuesBlessing l false = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.GreatKiddushOfMehoza

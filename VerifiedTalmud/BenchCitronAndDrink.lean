import VerifiedTalmud.Catalog
/-! 70a:15. Extract the ordered pairs directly from the three exchanges. Shmuel is cited specifically about the citron. Compare spelling with the two suggested alternatives. This does not quantify any person’s character. -/
namespace Talmud.BenchCitronAndDrink
open Catalog

def words : List String := ["א\"ל", "יתיב", "מר", "אקרפיטא", "א\"ל", "ומי", "סני", "ספסל", "דאמור", "רבנן", "או", "איצטבא", "דאמרי", "אינשי", "א\"ל", "ליכול", "מר", "אתרונגא", "אמר", "ליה", "הכי", "אמר", "שמואל", "כל", "האומר", "אתרונגא", "תילתא", "ברמות", "רוחא", "או", "אתרוג", "כדקריוה", "רבנן", "או", "אתרוגא", "דאמרי", "אינשי", "אמר", "ליה", "לישתי", "מר", "אנבגא", "אמר", "ליה", "מי", "סני", "איספרגוס", "דקריוה", "רבנן", "או", "אנפק", "דאמרי", "אינשי"]

abbrev alternatives (i : Nat) := (words[i]!, words[i+4]!)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 21).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 7 = ["ספסל", "דאמור", "רבנן", "או", "איצטבא", "דאמרי", "אינשי"] ∧
     (words.drop 29).take 8 = ["או", "אתרוג", "כדקריוה", "רבנן", "או", "אתרוגא", "דאמרי", "אינשי"] ∧
     (words.drop 46).take 7 = ["איספרגוס", "דקריוה", "רבנן", "או", "אנפק", "דאמרי", "אינשי"]) ∧
    ([alternatives 7, alternatives 30, alternatives 46] = [("ספסל","איצטבא"),("אתרוג","אתרוגא"),("איספרגוס","אנפק")]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 3 = ["ליכול", "מר", "אתרונגא"] ∧
     (words.drop 23).take 6 = ["כל", "האומר", "אתרונגא", "תילתא", "ברמות", "רוחא"]) ∧
    (words[17]! = words[25]! ∧ words[17]! ≠ (alternatives 30).1 ∧ words[17]! ≠ (alternatives 30).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BenchCitronAndDrink

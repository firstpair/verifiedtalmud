import VerifiedTalmud.Catalog
/-! 33a:9. Assume the lamp remains lit after the eastern one is tended. Model only the two prescribed branches after the required cleaning. -/
namespace Talmud.KeepingTheWesternLampAvailable
open Catalog

def words : List String := ["מי", "שזכה", "בדישון", "המנורה", "נכנס", "ומצא", "שתי", "נרות", "מערביים", "דולקין", "מדשן", "את", "המזרחי", "ומניח", "את", "המערבי", "דולק", "שממנו", "היה", "מדליק", "את", "המנורה", "של", "בין", "הערבים", "מצאו", "שכבה", "מדשנו", "ומדליקו", "ממזבח", "העולה", "נטל", "את", "הכוז", "ממעלה", "שניה", "והשתחוה", "ויצא:"]

abbrev fromAltar (burning : Bool) := !burning
abbrev ready (burning altarAvailable : Bool) := burning || (fromAltar burning && altarAvailable)

theorem textualCase (a : Bool) :
    ((words.drop 13).take 12 = ["ומניח", "את", "המערבי", "דולק", "שממנו", "היה", "מדליק", "את", "המנורה", "של", "בין", "הערבים"]) ∧
    (ready true a = true ∧ fromAltar true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (b : Bool) :
    ((words.drop 25).take 6 = ["מצאו", "שכבה", "מדשנו", "ומדליקו", "ממזבח", "העולה"]) ∧
    ((ready b true ≠ ready b false) ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.KeepingTheWesternLampAvailable

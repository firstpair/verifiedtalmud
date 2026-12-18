import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 18b:7. The question introduces two distinct commemorations. Use the thirteenth of Adar for the Greek general Nicanor and the twelfth for Trajan’s day as discussed in 18b:5–7. Apply Rav Ashi’s answer at 18b:6 to the two days introduced here. Compare explicit cancellation of Trajan’s day with merely lacking an independent observance. Test only these grounds for excluding a fast. -/
namespace Talmud.AdjacentCommemorationsInAdar
open Catalog

def words : List String := ["מאי", "ניקנור", "ומאי", "טוריינוס", "דתניא", "ניקנור", "אחד", "מאפרכי", "יוונים", "היה", "ובכל", "יום", "ויום", "היה", "מניף", "ידו", "על", "יהודה", "וירושלים", "ואומר", "אימתי", "תפול", "בידי", "וארמסנה", "וכשגברה", "מלכות", "בית", "חשמונאי", "ונצחום", "קצצו", "בהונות", "ידיו", "ורגליו", "ותלאום", "בשערי", "ירושלים", "ואמרו", "פה", "שהיה", "מדבר", "בגאוה", "וידים", "שהיו", "מניפות", "על", "ירושלים", "תעשה", "בהם", "נקמה"]

abbrev protected2026 (own cancelled nextDay : Bool) := (own || nextDay) && !cancelled

def inPassage (p : Person) : Bool :=
  if p = «nicanor-greek-general» then decide ((words.drop 4).take 2 = ["דתניא", "ניקנור"]) else
  if p = «trajanus» then decide ((words.drop 3).take 1 = ["טוריינוס"]) else
  false

theorem textualCase (n t d : Nat) :
    (inPassage «nicanor-greek-general» = true ∧
     inPassage «trajanus» = true ∧
     (words.drop 0).take 4 = ["מאי", "ניקנור", "ומאי", "טוריינוס"]) ∧
    (n = 13 → t = 12 → (d + 1 = n ↔ d = t)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e : Bool) :
    (inPassage «nicanor-greek-general» = true ∧
     inPassage «trajanus» = true ∧
     (words.drop 0).take 10 = ["מאי", "ניקנור", "ומאי", "טוריינוס", "דתניא", "ניקנור", "אחד", "מאפרכי", "יוונים", "היה"]) ∧
    (protected2026 true true e ≠ protected2026 false false e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.AdjacentCommemorationsInAdar

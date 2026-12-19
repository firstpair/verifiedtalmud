import VerifiedTalmud.Catalog
/-! 69a:4. Under Rabbi Eliezer’s reply the bare risk of eventual invalidity can attend slaughter itself as well as preparatory work. Both occur without a prior override in this comparison. The reconstruction puts the risk argument first. Rabbi Akiva then contrasts facilitating acts after slaughter has already overridden Shabbat with preparations before that override. This tests the analogy, not a blanket permission. -/
namespace Talmud.OrderOfThePassoverObjections
open Catalog

def words : List String := ["אי", "הכי", "משחט", "נמי", "לא", "נשחט", "שמא", "ימצא", "זבח", "פסול", "ונמצא", "מחלל", "את", "השבת", "למפרע", "אלא", "הא", "אמר", "ליה", "ברישא", "ופרכיה", "והדר", "א\"ל", "הך", "דמה", "לי", "אם", "דחו:"]

def context69ap2 : List String := ["תניא", "אמר", "רבי", "אליעזר", "ומה", "לי", "אם", "דחו", "מכשירי", "מצוה", "שלאחר", "שחיטה", "את", "השבת", "דאיתעביד", "ליה", "מצוה", "לא", "ידחו", "מכשירי", "מצוה", "שלפני", "שחיטה", "את", "השבת"]
def context69ap3 : List String := ["אמר", "לו", "ר'", "עקיבא", "דמה", "לי", "אם", "דחו", "מכשירי", "מצוה", "שלאחר", "שחיטה", "את", "השבת", "שהרי", "דחתה", "שחיטה", "את", "השבת", "תאמר", "ידחו", "מכשירי", "מצוה", "שלפני", "שחיטה", "את", "השבת", "שלא", "דחתה", "שחיטה", "את", "השבת", "דבר", "אחר", "שמא", "ימצא", "זבח", "פסול", "ונמצא", "מחלל", "את", "השבת", "למפרע"]
def byRisk (_isSlaughter mayFail : Bool) := !mayFail
def byPrecedent (afterSlaughter : Bool) := afterSlaughter
def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context69ap2.drop 2).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-akiva» then decide ((context69ap3.drop 2).take 2 = ["ר'", "עקיבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 6 = ["אי", "הכי", "משחט", "נמי", "לא", "נשחט"] ∧
     (words.drop 6).take 4 = ["שמא", "ימצא", "זבח", "פסול"]) ∧
    (byRisk false r = byRisk true r ∧ byRisk true true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 16).take 5 = ["הא", "אמר", "ליה", "ברישא", "ופרכיה"] ∧
     (words.drop 21).take 7 = ["והדר", "א\"ל", "הך", "דמה", "לי", "אם", "דחו:"]) ∧
    (((context69ap3.drop 14).take 5 = ["שהרי", "דחתה", "שחיטה", "את", "השבת"]) ∧ (byPrecedent true ≠ byPrecedent false ∧ byPrecedent true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OrderOfThePassoverObjections

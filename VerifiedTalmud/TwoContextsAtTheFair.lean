import VerifiedTalmud.Catalog
/-! 13a:14, 13a:16. Rabbi Yoḥanan distinguishes the taxed merchant from the untaxed householder. Limit Rabbi Natan’s objection here to the tax. Different collections can explain different rulings. The alternative description continues on the next page. Abaye distinguishes consecrated animals on grounds of disrespect to sacred property. The flag tests only the scope of that distinction. -/
namespace Talmud.TwoContextsAtTheFair
open Catalog

def paragraph14 : List String := ["ולא", "קשיא", "כאן", "בלוקח", "מן", "התגר", "דשקלי", "מיכסא", "מיניה", "כאן", "בלוקח", "מבעל", "הבית", "דלא", "שקלי", "מיכסא", "מיניה"]
def paragraph16 : List String := ["אמר", "מר", "ואיזוהי", "עיקור", "מנשר", "פרסותיה", "מן", "הארכובה", "ולמטה", "ורמינהי", "אין", "מקדישין", "ואין", "מחרימין", "ואין", "מעריכין", "בזה\"ז", "ואם", "הקדיש", "והחרים", "והעריך", "בהמה", "תיעקר", "פירות", "כסות", "וכלים"]
def context13ap2 : List String := ["מיתיבי", "רבי", "נתן", "אומר", "יום", "שעבודת", "כוכבים", "מנחת", "בו", "את", "המכס", "מכריזין", "ואומרים", "כל", "מי", "שנוטל", "עטרה", "ויניח", "בראשו", "ובראש", "חמורו", "לכבוד", "עבודת", "כוכבים", "יניח", "לו", "את", "המכס", "ואם", "לאו", "אל", "יניח", "לו", "את", "המכס"]
def context13ap13 : List String := ["אלמא", "פליגי", "אמר", "לך", "רבי", "יוחנן", "לעולם", "לא", "פליגי"]
def context13ap15 : List String := ["אמר", "מר", "בהמה", "תיעקר", "והא", "איכא", "צער", "בעלי", "חיים", "אמר", "אביי", "אמר", "רחמנא", "(יהושע", "יא,", "ו)", "את", "סוסיהם", "תעקר"]
def context13bp1 : List String := ["ירקבו", "מעות", "וכלי", "מתכות", "יוליכם", "לים", "המלח", "ואיזהו", "עיקור", "נועל", "דלת", "בפניה", "והיא", "מתה", "מאיליה"]
def context13bp2 : List String := ["אמר", "אביי", "שאני", "התם", "משום", "בזיון", "קדשים", "ונשחטיה", "מישחט", "אתו", "בהו", "לידי", "תקלה"]
def words : List String := paragraph14 ++ paragraph16

def taxConcern (collected : Bool) := collected
def sameProcedure (sacred : Bool) := !sacred

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((context13ap2.drop 1).take 3 = ["רבי", "נתן", "אומר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context13ap13.drop 2).take 4 = ["אמר", "לך", "רבי", "יוחנן"]) else
  if p = «abaye» then decide ((context13ap15.drop 9).take 2 = ["אמר", "אביי"]) else
  false

theorem merchant (a b : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 7 = ["כאן", "בלוקח", "מן", "התגר", "דשקלי", "מיכסא", "מיניה"] ∧
     (words.drop 9).take 8 = ["כאן", "בלוקח", "מבעל", "הבית", "דלא", "שקלי", "מיכסא", "מיניה"]) ∧
    (taxConcern a ≠ taxConcern b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem distinction (consecrated : Bool) :
    (inPassage «abaye» = true ∧
     (context13bp1.drop 7).take 5 = ["ואיזהו", "עיקור", "נועל", "דלת", "בפניה"] ∧
     (context13bp2.drop 4).take 3 = ["משום", "בזיון", "קדשים"] ∧
     (words.drop 17).take 4 = ["אמר", "מר", "ואיזוהי", "עיקור"] ∧
     (words.drop 26).take 3 = ["ורמינהי", "אין", "מקדישין"] ∧
     (words.drop 38).take 2 = ["בהמה", "תיעקר"]) ∧
    (sameProcedure consecrated = true ↔ consecrated = false) := by
  refine ⟨by decide, ?_⟩
  cases consecrated <;> decide

end Talmud.TwoContextsAtTheFair

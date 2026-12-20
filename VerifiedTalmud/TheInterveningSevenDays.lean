import VerifiedTalmud.Catalog
/-! 33a:11, 33a:19. In Abaye’s reading the intervening seven-day provision interrupts the rule. In Rava’s, even if distance is immaterial the inclusive word blocks restriction. Compare the two objections as independent inputs. Take the alternative explanation following Rabbi Meir’s objection. Compare Rami bar Ḥama’s proposal to include the partial day with counting from the next day, before resolving Rava’s question about interruption. -/
namespace Talmud.TheInterveningSevenDays
open Catalog

def paragraph11 : List String := ["אימא", "ותהי", "נדתה", "עליו", "כלל", "וכל", "המשכב", "פרט", "כלל", "ופרט", "אין", "בכלל", "אלא", "מה", "שבפרט", "משכב", "ומושב", "אין", "מידי", "אחרינא", "לא"]
def paragraph19 : List String := ["דבר", "אחר", "יום", "שפוסקת", "בו", "סופרתו", "למנין", "שבעה"]
def context33ap12 : List String := ["אמר", "אביי", "יטמא", "ז'", "ימים", "מפסיק", "הענין", "הוי", "כלל", "ופרט", "המרוחקין", "זה", "מזה", "וכל", "כלל", "ופרט", "המרוחקין", "זה", "מזה", "אין", "דנין", "אותו", "בכלל", "ופרט"]
def context33ap13 : List String := ["רבא", "אמר", "לעולם", "דנין", "וכל", "ריבויא", "הוא"]
def context33ap20 : List String := ["מתקיף", "לה", "רמי", "בר", "חמא", "ותספרנו", "ואנן", "נמי", "ניספריה", "דקיימא", "לן", "מקצת", "היום", "ככולו"]
def context33ap17 : List String := ["והן", "יושבות", "על", "דם", "וכו'", "תניא", "אר\"מ", "אם", "הן", "יושבות", "על", "כל", "דם", "ודם", "תקנה", "גדולה", "היא", "להן"]
def context33ap21 : List String := ["אמר", "רבא", "אם", "כן", "שכבת", "זרע", "דסתר", "בזיבה", "היכי", "משכחת", "לה", "והא", "מקצת", "היום", "ככולו"]
def words : List String := paragraph11 ++ paragraph19

def narrow (ignoreDistance separated inclusive : Bool) :=
  (ignoreDistance || !separated) && !inclusive
def finishDay (day : Nat) (includePart : Bool) := day + if includePart then 6 else 7

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context33ap12.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((context33ap13.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «rami-b-hama» then decide ((context33ap20.drop 2).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rabbi-meir» then decide ((context33ap17.drop 6).take 1 = ["אר\"מ"]) else
  false

theorem particular (d i : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 7 = ["כלל", "ופרט", "אין", "בכלל", "אלא", "מה", "שבפרט"]) ∧
    (narrow false d false ≠ narrow true d i ↔ d ≠ i) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases i <;> decide

theorem partialDay (n : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rami-b-hama» = true ∧
     (context33ap21.drop 4).take 4 = ["שכבת", "זרע", "דסתר", "בזיבה"] ∧
     (words.drop 23).take 6 = ["יום", "שפוסקת", "בו", "סופרתו", "למנין", "שבעה"]) ∧
    (finishDay n true + 1 = finishDay n false ∧ finishDay n true - n + 1 = 7) := by
  refine ⟨by decide, ?_⟩
  simp [finishDay] <;> omega

end Talmud.TheInterveningSevenDays

import VerifiedTalmud.Catalog
/-! 75b:9–11. Flow 1 is dripping, 2 spurting: one who drips only because the organ was severed; without the injury it spurts. The flag marks a severed organ. Rabbi Ḥiyya bar Abba thought to declare him fit; Rabbi Asi answered in the name of Rabbi Yehoshua ben Levi, written in the abbreviation and so not linked, that any damage to the corona disqualifies. -/
namespace Talmud.CoronaMissingDisqualifies
open Catalog

def paragraph9 : List String := ["ואימא", "מחוטמו", "מי", "כתיב", "בשפוך", "כרות", "שפכה", "כתיב", "מי", "שעל", "ידי", "כריתה", "שופך", "שלא", "על", "ידי", "כריתה", "אינו", "שופך", "אלא", "מקלח", "לאפוקי", "האי", "דאידי", "ואידי", "שופך", "הוא"]
def paragraph10 : List String := ["במתניתא", "תנא", "נאמר", "לא", "יבא", "פצוע", "דכא", "ונאמר", "לא", "יבא", "ממזר", "מה", "להלן", "באותו", "מקום", "אף", "כאן", "באותו", "מקום"]
def paragraph11 : List String := ["ניקב", "למטה", "מעטרה", "שכנגדו", "למעלה", "מעטרה", "סבר", "רבי", "חייא", "בר", "אבא", "לאכשורי", "א\"ל", "רבי", "אסי", "הכי", "אמר", "ריב\"ל", "עטרה", "כל", "שהיא", "מעכבת:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev flow (severed : Bool) : Nat := if severed then 1 else 2
abbrev disqualified (coronaDamage : Nat) : Bool := decide (coronaDamage > 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 52).take 5 = ["סבר", "רבי", "חייא", "בר", "אבא"]) else
  if p = «rabbi-assi» then decide ((words.drop 59).take 3 = ["רבי", "אסי", "הכי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 8).take 13 = ["מי", "שעל", "ידי", "כריתה", "שופך", "שלא", "על", "ידי", "כריתה", "אינו", "שופך", "אלא", "מקלח"]) ∧
    (flow true = 1 ∧ flow false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 64).take 3 = ["עטרה", "כל", "שהיא"]) ∧
    (disqualified 1 = true ∧ disqualified 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CoronaMissingDisqualifies

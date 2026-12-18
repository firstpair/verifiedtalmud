import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 85b:4–6. The flags mark whether the portions of an offering of lesser sanctity, placed on the altar before the blood was sprinkled, descend and whether they are subject to misuse. Rabbi Ami had asked why descent was not also in doubt. The flags mark a film on the eye and consecration that preceded the blemish. -/
namespace Talmud.PortionsOfferedBeforeSprinkling
open Catalog

def paragraph4 : List String := ["רב", "נחמן", "בר", "יצחק", "מתני", "הכי", "א\"ר", "חייא", "בר", "אבא", "בעי", "רבי", "יוחנן", "אימורי", "קדשים", "קלים", "שהעלן", "לפני", "זריקת", "דמן", "יש", "בהן", "מעילה", "או", "לא", "א\"ל", "רבי", "אמי", "ותיבעי", "לך", "ירידה", "א\"ל", "ירידה", "לא", "קא", "מיבעי'", "לי", "דנעשו", "לחמו", "של", "מזבח", "כי", "קמיבעי'", "לי", "מעילה", "ופשיט", "הכי", "לא", "ירדו", "ואין", "בהן", "מעילה:"]
def paragraph5 : List String := ["ואלו", "לא", "היה", "פסולן", "[וכו']:"]
def paragraph6 : List String := ["א\"ר", "יוחנן", "לא", "הכשיר", "ר\"ע", "אלא", "בדוקין", "שבעין", "הואיל", "וכשרים", "בעופות", "והוא", "שקדם", "הקדשן", "את", "מומן", "ומודה", "ר\"ע", "בעולת", "נקבה", "דכשקדם", "מומה", "להקדשה", "דמיא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev resolved (descends misuse : Bool) := !descends && !misuse
abbrev akivaFit (eyeFilm consecratedFirst : Bool) := eyeFilm && consecratedFirst

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 0).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 7).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 3 = ["בעי", "רבי", "יוחנן"]) else
  if p = «rabbi-ammi» then decide ((words.drop 26).take 2 = ["רבי", "אמי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((paragraph6.drop 3).take 2 = ["הכשיר", "ר\"ע"]) else
  false

theorem textualCase (d m : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 47).take 5 = ["לא", "ירדו", "ואין", "בהן", "מעילה:"]) ∧
    (resolved d m = true ↔ d = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

theorem consequence (e c : Bool) :
    (participant «rabbi-akiva» = true) ∧
    ((inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 63).take 5 = ["בדוקין", "שבעין", "הואיל", "וכשרים", "בעופות"] ∧
     (words.drop 68).take 5 = ["והוא", "שקדם", "הקדשן", "את", "מומן"]) ∧
    (akivaFit e c = true ↔ e = true ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> cases c <;> decide

end Talmud.PortionsOfferedBeforeSprinkling

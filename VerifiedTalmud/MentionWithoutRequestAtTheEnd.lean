import VerifiedTalmud.Catalog
/-! 4b:8–11. The first flag marks the season of mentioning, which Rabba ends when the time of slaughtering the Paschal lamb passes; the second marks the request itself. At both ends of the season one mentions without requesting. The first flag marks the mention, the second a request that follows. At the start the mention prepares the request; at the end no request follows, so it is no appeasement. The Gemara therefore settles on Ulla’s explanation. -/
namespace Talmud.MentionWithoutRequestAtTheEnd
open Catalog

def paragraph8 : List String := ["א\"ל", "אביי", "שאלה", "ביו\"ט", "מי", "איכא"]
def paragraph9 : List String := ["א\"ל", "אין", "שואל", "מתורגמן", "וכי", "מתורגמן", "שואל", "דבר", "שאינו", "צריך", "לצבור", "אלא", "מחוורתא", "כדעולא"]
def paragraph10 : List String := ["רבה", "אמר", "מאי", "עד", "שיעבור", "הפסח", "עד", "שיעבור", "זמן", "שחיטת", "הפסח", "וכתחילתו", "כן", "סופו", "מה", "תחילתו", "מזכיר", "אע\"פ", "שאינו", "שואל", "אף", "סופו", "מזכיר", "אע\"פ", "שאינו", "שואל"]
def paragraph11 : List String := ["א\"ל", "אביי", "בשלמא", "תחילתו", "מזכיר", "הזכרה", "נמי", "ריצוי", "שאלה", "היא", "אלא", "סופו", "מאי", "ריצוי", "שאלה", "איכא", "אלא", "מחוורתא", "כדעולא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev mentionsRain (inSeason requesting : Bool) := inSeason || requesting
abbrev appeasement (mentions requestFollows : Bool) := mentions && requestFollows

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 2 = ["אביי", "שאלה"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 20).take 3 = ["רבה", "אמר", "מאי"]) else
  if p = «ulla» then decide ((words.drop 18).take 2 = ["מחוורתא", "כדעולא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 34).take 12 = ["מה", "תחילתו", "מזכיר", "אע\"פ", "שאינו", "שואל", "אף", "סופו", "מזכיר", "אע\"פ", "שאינו", "שואל"]) ∧
    (mentionsRain true false = true ∧ mentionsRain false false = false ∧ mentionsRain s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 48).take 8 = ["בשלמא", "תחילתו", "מזכיר", "הזכרה", "נמי", "ריצוי", "שאלה", "היא"]) ∧
    (appeasement true false = false ∧ appeasement true true = true ∧ appeasement false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MentionWithoutRequestAtTheEnd

import VerifiedTalmud.Catalog
/-! 121a:2–4. The first flag marks reading elil as the nuchal ligament, which cannot be healed; the second that the word in the verse is meant. Flesh cut by the knife heals, so Reish Lakish’s reading seems not to fit the verse. All agree the elil of the verse is the ligament; Rabbi Yoḥanan and Reish Lakish disagree only on the alal of the mishna, which the verse does not bind. -/
namespace Talmud.PhysiciansOfElil
open Catalog

def paragraph2 : List String := ["והאלל:", "מאי", "אלל", "רבי", "יוחנן", "אמר", "מרטקא", "ור\"ל", "אמר", "בשר", "שפלטתו", "סכין"]
def paragraph3 : List String := ["מיתיבי", "(איוב", "יג,", "ד)", "ואולם", "אתם", "טופלי", "שקר", "רופאי", "אליל", "כולכם", "בשלמא", "למאן", "דאמר", "מרטקא", "היינו", "דלאו", "בר", "רפואה", "הוא", "אלא", "למאן", "דאמר", "בשר", "שפלטתו", "סכין", "בר", "רפואה", "הוא"]
def paragraph4 : List String := ["באלל", "דקרא", "דכ\"ע", "לא", "פליגי", "כי", "פליגי", "באלל", "דמתניתין"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev healable (ligament : Bool) : Bool := !ligament
abbrev fitsVerse (ligament verseAlal : Bool) := !verseAlal || !healable ligament

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 3 = ["רבי", "יוחנן", "אמר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 7).take 2 = ["ור\"ל", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 3).take 4 = ["רבי", "יוחנן", "אמר", "מרטקא"]) ∧
    (fitsVerse true true = true ∧ fitsVerse false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 46).take 4 = ["כי", "פליגי", "באלל", "דמתניתין"]) ∧
    (fitsVerse l false = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.PhysiciansOfElil

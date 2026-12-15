import VerifiedTalmud.Catalog
/-! 9b:15–16. Had they all gone up like a wall in Ezra’s days they would be like silver that does not rot; going up partly, like doors, they are like cedar, which rots. A worm, sasmagor; Rabbi Abba explains that after the last prophets died only the Divine Voice remained. -/
namespace Talmud.CedarRotAndTheDivineVoice
open Catalog

def paragraph15 : List String := ["ריש", "לקיש", "הוי", "סחי", "בירדנא", "אתא", "רבה", "בר", "בר", "חנה", "יהב", "ליה", "ידא", "א\"ל", "אלהא", "סנינא", "לכו", "דכתיב", "(שיר", "השירים", "ח,", "ט)", "אם", "חומה", "היא", "נבנה", "עליה", "טירת", "כסף", "ואם", "דלת", "היא", "נצור", "עליה", "לוח", "ארז", "אם", "עשיתם", "עצמכם", "כחומה", "ועליתם", "כולכם", "בימי", "עזרא", "נמשלתם", "ככסף", "שאין", "רקב", "שולט", "בו", "עכשיו", "שעליתם", "כדלתות", "נמשלתם", "כארז", "שהרקב", "שולט", "בו"]
def paragraph16 : List String := ["מאי", "ארז", "אמר", "עולא", "ססמגור", "מאי", "ססמגור", "אמר", "רבי", "אבא", "בת", "קול", "כדתניא", "משמתו", "נביאים", "האחרונים", "חגי", "זכריה", "ומלאכי", "נסתלקה", "רוח", "הקדש", "מישראל", "ועדיין", "היו", "משתמשין", "בבת", "קול"]

def words : List String := paragraph15 ++ paragraph16
abbrev rots (asWall allWentUp : Bool) : Bool := !(asWall && allWentUp)
abbrev lastProphets : List String := ["Haggai", "Zechariah", "Malachi"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 6).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «ezra» then decide ((words.drop 42).take 2 = ["בימי", "עזרא"]) else
  if p = «ulla» then decide ((words.drop 60).take 2 = ["אמר", "עולא"]) else
  if p = «rabbi-abba» then decide ((words.drop 65).take 3 = ["אמר", "רבי", "אבא"]) else
  if p = «haggai» then decide ((words.drop 74).take 1 = ["חגי"]) else
  if p = «zechariah» then decide ((words.drop 75).take 1 = ["זכריה"]) else
  if p = «malachi» then decide ((words.drop 76).take 1 = ["ומלאכי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «ezra» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «haggai» = true ∧
     inPassage «zechariah» = true ∧
     inPassage «malachi» = true ∧
     (words.drop 44).take 6 = ["נמשלתם", "ככסף", "שאין", "רקב", "שולט", "בו"]) ∧
    (rots true true = false ∧ rots false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «ezra» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «haggai» = true ∧
     inPassage «zechariah» = true ∧
     inPassage «malachi» = true ∧
     (words.drop 77).take 4 = ["נסתלקה", "רוח", "הקדש", "מישראל"]) ∧
    (lastProphets.length = 3 ∧ "Malachi" ∈ lastProphets) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CedarRotAndTheDivineVoice

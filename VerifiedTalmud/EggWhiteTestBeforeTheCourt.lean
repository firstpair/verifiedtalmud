import VerifiedTalmud.Catalog
/-! 57a:18–19. The first flag marks a divorce, the second proven adultery. Once the stain was shown to be egg white the charge failed, so he was flogged and made to pay. His tradition from Shammai the Elder: heated, egg white hardens while semen is absorbed. The flags mark heating and hardening. -/
namespace Talmud.EggWhiteTestBeforeTheCourt
open Catalog

def paragraph18 : List String := ["פתח", "אידך", "ואמר", "מעשה", "באדם", "אחד", "שנתן", "עיניו", "באשתו", "לגרשה", "והיתה", "כתובתה", "מרובה", "מה", "עשה", "הלך", "וזימן", "את", "שושביניו", "והאכילן", "והשקן", "שיכרן", "והשכיבן", "על", "מיטה", "אחת", "והביא", "לובן", "ביצה", "והטיל", "ביניהן", "והעמיד", "להן", "עדים", "ובא", "לבית", "דין"]
def paragraph19 : List String := ["היה", "שם", "זקן", "אחד", "מתלמידי", "שמאי", "הזקן", "ובבא", "בן", "בוטא", "שמו", "אמר", "להן", "כך", "מקובלני", "משמאי", "הזקן", "לובן", "ביצה", "סולד", "מן", "האור", "ושכבת", "זרע", "דוחה", "מן", "האור", "בדקו", "ומצאו", "כדבריו", "והביאוהו", "לב\"ד", "והלקוהו", "והגבוהו", "כתובתה", "ממנו"]

def words : List String := paragraph18 ++ paragraph19
abbrev paysKetubah (divorces adulteryProven : Bool) := divorces && !adulteryProven
abbrev showsSemen (heated hardened : Bool) := heated && !hardened

def inPassage (p : Person) : Bool :=
  if p = «bava-b-buta» then decide ((words.drop 44).take 3 = ["ובבא", "בן", "בוטא"]) else
  if p = «shammai» then decide ((words.drop 42).take 2 = ["שמאי", "הזקן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «bava-b-buta» = true ∧
     inPassage «shammai» = true ∧
     (words.drop 10).take 3 = ["והיתה", "כתובתה", "מרובה"]) ∧
    (paysKetubah true false = true ∧ paysKetubah d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (h : Bool) :
    (inPassage «bava-b-buta» = true ∧
     inPassage «shammai» = true ∧
     (words.drop 54).take 10 = ["לובן", "ביצה", "סולד", "מן", "האור", "ושכבת", "זרע", "דוחה", "מן", "האור"]) ∧
    (showsSemen true true = false ∧ showsSemen false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.EggWhiteTestBeforeTheCourt

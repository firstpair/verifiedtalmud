import VerifiedTalmud.Catalog
/-! 16a:16–17. The flags mark that he is burdened with a family and that he has nothing. Rabbi Yehuda (bar Ilai, in a baraita) requires one burdened who has nothing, whose house is empty, so that his prayer is wholehearted. He must know how to read the Torah, the Prophets and the Writings: three parts. -/
namespace Talmud.PrayerLeaderBurdenedAndExpert
open Catalog

def paragraph16 : List String := ["עמדו", "בתפלה", "מורידין", "לפני", "התיבה", "זקן", "כו':", "תנו", "רבנן", "עמדו", "בתפלה", "אע\"פ", "שיש", "שם", "זקן", "וחכם", "אין", "מורידין", "לפני", "התיבה", "אלא", "אדם", "הרגיל", "(איזהו", "רגיל)", "ר'", "יהודה", "אומר", "מטופל", "ואין", "לו", "ויש", "לו", "יגיעה", "בשדה", "וביתו", "ריקם"]
def paragraph17 : List String := ["ופרקו", "נאה", "ושפל", "ברך", "ומרוצה", "לעם", "ויש", "לו", "נעימה", "וקולו", "ערב", "ובקי", "לקרות", "בתורה", "ובנביאים", "ובכתובים", "ולשנות", "במדרש", "בהלכות", "ובאגדות", "ובקי", "בכל", "הברכות", "כולן", "ויהבו", "ביה", "רבנן", "עינייהו", "בר'", "יצחק", "בר", "אמי"]

def words : List String := paragraph16 ++ paragraph17
abbrev describedLeader (p : Person) (burdened hasNothing : Bool) : Bool := decide (p = «rabbi-yehudah-b-ilai») && burdened && hasNothing
abbrev scriptureParts (torah prophets writings : Nat) : Nat := torah + prophets + writings

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 25).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (b n : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 5 = ["יהודה", "אומר", "מטופל", "ואין", "לו"]) ∧
    (describedLeader «rabbi-yehudah-b-ilai» b n = true ↔ b = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases n <;> decide

theorem consequence (t p w : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 48).take 5 = ["ובקי", "לקרות", "בתורה", "ובנביאים", "ובכתובים"]) ∧
    (t = 1 → p = 1 → w = 1 → scriptureParts t p w = 3) := by
  refine ⟨by decide, ?_⟩
  unfold scriptureParts
  omega

end Talmud.PrayerLeaderBurdenedAndExpert

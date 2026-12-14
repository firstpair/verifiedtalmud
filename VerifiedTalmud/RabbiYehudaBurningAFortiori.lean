import VerifiedTalmud.Catalog
/-! 27b:8–10. The first flag says the lesser case, leftover sacrificial meat, requires burning; the second that leaven is more stringent, being subject to “it shall not be seen and shall not be found”. Both hold, so leaven requires burning a fortiori. A derivation that begins with a stringency and ends with a leniency is no derivation: if burning were required, one who found no wood would sit idle and keep his leaven. The first flag says the derivation starts stringently, the second that it ends leniently. -/
namespace Talmud.RabbiYehudaBurningAFortiori
open Catalog

def paragraph8 : List String := ["ר'", "יהודה", "אומר", "אין", "ביעור", "וכו':", "תניא", "א\"ר", "יהודה", "אין", "ביעור", "חמץ", "אלא", "שריפה", "והדין", "נותן", "ומה", "נותר", "שאינו", "בבל", "יראה", "ובל", "ימצא", "טעון", "שריפה", "חמץ", "שישנו", "בבל", "יראה", "ובל", "ימצא", "לא", "כל", "שכן", "שטעון", "שריפה"]
def paragraph9 : List String := ["אמרו", "לו", "כל", "דין", "שאתה", "דן", "תחלתו", "להחמיר", "וסופו", "להקל", "אינו", "דין", "לא", "מצא", "עצים", "לשורפו", "יהא", "יושב", "ובטל", "והתורה", "אמרה", "(שמות", "יב,", "טו)", "תשביתו", "שאור", "מבתיכם", "בכל", "דבר", "שאתה", "יכול", "להשביתו"]
def paragraph10 : List String := ["חזר", "ר'", "יהודה", "ודנו", "דין", "אחר", "נותר", "אסור", "באכילה", "וחמץ", "אסור", "באכילה", "מה", "נותר", "בשריפה", "אף", "חמץ", "בשריפה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev aFortiori (lesserNeedsBurning moreStringent : Bool) : Bool := lesserNeedsBurning && moreStringent
abbrev validDerivation (startsStringent endsLenient : Bool) : Bool := !(startsStringent && endsLenient)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 68).take 4 = ["חזר", "ר'", "יהודה", "ודנו"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 25).take 11 = ["חמץ", "שישנו", "בבל", "יראה", "ובל", "ימצא", "לא", "כל", "שכן", "שטעון", "שריפה"]) ∧
    (aFortiori true true = true ∧ aFortiori false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 38).take 10 = ["כל", "דין", "שאתה", "דן", "תחלתו", "להחמיר", "וסופו", "להקל", "אינו", "דין"]) ∧
    (validDerivation true true = false ∧ validDerivation s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RabbiYehudaBurningAFortiori

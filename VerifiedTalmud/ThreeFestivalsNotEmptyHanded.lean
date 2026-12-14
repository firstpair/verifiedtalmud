import VerifiedTalmud.Catalog
/-! 7a:10–12. Three: Pesaḥ, Shavuot and Sukkot, one each. Not where one came without an offering, but where he came and brought one; the flags mark coming and bringing. -/
namespace Talmud.ThreeFestivalsNotEmptyHanded
open Catalog

def paragraph10 : List String := ["איתיביה", "ר'", "יוסי", "בר'", "יהודה", "אומר", "שלש", "רגלים", "בשנה", "נצטוו", "ישראל", "לעלות", "ברגל", "בחג", "המצות", "ובחג", "השבועות", "ובחג", "הסוכות", "ואין", "נראין", "חצאין", "משום", "שנאמר", "כל", "זכורך", "ואין", "נראין", "ריקנים", "משום", "שנאמר", "ולא", "יראו", "פני", "ריקם", "א\"ל", "בעיקר", "הרגל"]
def paragraph11 : List String := ["איתיביה", "ר'", "יוחנן", "לריש", "לקיש", "יראה", "יראה", "מה", "אני", "בחנם", "אף", "אתם", "בחנם"]
def paragraph12 : List String := ["אלא", "כל", "היכא", "דאתא", "ולא", "אייתי", "דכולי", "עלמא", "לא", "פליגי", "דעייל", "ומתחזי", "ונפיק", "כי", "פליגי", "דאתא", "ואייתי"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev festivals (pesach shavuot sukkot : Nat) := pesach + shavuot + sukkot
abbrev disputed (came brought : Bool) := came && brought

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 2).take 3 = ["יוסי", "בר'", "יהודה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 38).take 3 = ["איתיביה", "ר'", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 41).take 2 = ["לריש", "לקיש"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 6).take 7 = ["שלש", "רגלים", "בשנה", "נצטוו", "ישראל", "לעלות", "ברגל"]) ∧
    (festivals 1 1 1 = n → n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold festivals
  omega

theorem consequence (b : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 64).take 4 = ["כי", "פליגי", "דאתא", "ואייתי"]) ∧
    (disputed true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ThreeFestivalsNotEmptyHanded

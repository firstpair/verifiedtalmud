import VerifiedTalmud.Catalog
/-! 11b:16–19. Tammuz has twenty-nine days, so from the seventeenth of Tammuz to the ninth of Av is twenty-one days. The baraita is Rabbi Yosei’s (taken to be Rabbi Yosei ben Ḥalafta); the watch of Jehoiarib was serving that day. The first flag marks an animal needed for the daily offering, the second a lamb. A young bull happened to come to them; it could not serve as the daily offering, which needs a lamb, so it was brought as a voluntary burnt offering. -/
namespace Talmud.SongOnTheDayOfDestruction
open Catalog

def paragraph16 : List String := ["ת\"ש", "רבי", "יוסי", "אומר", "מגלגלין", "זכות", "ליום", "זכאי", "וחובה", "ליום", "חייב"]
def paragraph17 : List String := ["אמרו", "כשחרב", "הבית", "בראשונה", "אותו", "היום", "תשעה", "באב", "היה", "ומוצאי", "שבת", "היה", "ומוצאי", "שביעית", "היתה", "ומשמרתו", "של", "יהויריב", "היתה", "והיו", "כהנים", "ולוים", "עומדים", "על", "דוכנן", "ואומרים", "שירה", "ומה", "שירה", "אמרו", "(תהלים", "צד,", "כג)", "וישב", "עליהם", "את", "אונם", "וברעתם", "יצמיתם", "ולא", "הספיקו", "לומר", "יצמיתם", "ה'", "אלהינו", "עד", "שבאו", "אויבים", "וכבשום", "וכן", "בשניה"]
def paragraph18 : List String := ["האי", "שירה", "מאי", "עבידתיה", "אילימא", "דעולת", "חובה", "מי", "הואי", "בי\"ז", "בתמוז", "בטל", "התמיד", "אלא", "לאו", "דעולת", "נדבה"]
def paragraph19 : List String := ["ותסברא", "מ\"ש", "דעולת", "חובה", "דלא", "הואי", "ומ\"ש", "דעולת", "נדבה", "דהואי", "הא", "לא", "קשיא", "בן", "בקר", "אקראי", "בעלמא", "הוא", "דאיתרמיא", "להו"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev daysBetween (tammuzDay avDay : Nat) : Nat := (29 - tammuzDay) + avDay
abbrev offered (forDaily isLamb : Bool) : Bool := !forDaily || isLamb

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 3 = ["רבי", "יוסי", "אומר"]) else
  if p = «yehoyariv» then decide ((words.drop 28).take 1 = ["יהויריב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «yehoyariv» = true ∧
     (words.drop 73).take 6 = ["בטל", "התמיד", "אלא", "לאו", "דעולת", "נדבה"]) ∧
    (daysBetween 17 9 = 21) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «yehoyariv» = true ∧
     (words.drop 92).take 4 = ["בן", "בקר", "אקראי", "בעלמא"]) ∧
    (offered d false = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SongOnTheDayOfDestruction

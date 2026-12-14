import VerifiedTalmud.Catalog
/-! 29a:11–12. A deleterious matter is brought on an inauspicious day; the first flag marks a calamity, the second an inauspicious day. The date by Av, the end of Shabbat, the year after the Sabbatical Year, the watch of Jehoiarib, and the Levites singing on their platform: five. -/
namespace Talmud.DestructionOnTheDayOfGuilt
open Catalog

def paragraph11 : List String := ["ובשניה", "מנלן", "דתניא", "מגלגלין", "זכות", "ליום", "זכאי", "וחובה", "ליום", "חייב"]
def paragraph12 : List String := ["אמרו", "כשחרב", "בית", "המקדש", "בראשונה", "אותו", "היום", "ערב", "תשעה", "באב", "היה", "ומוצאי", "שבת", "היה", "ומוצאי", "שביעית", "היתה", "ומשמרתה", "של", "יהויריב", "היתה", "והלוים", "היו", "אומרי'", "שירה", "ועומדין", "על", "דוכנם", "ומה", "שירה", "היו", "אומרים", "(תהלים", "צד,", "כג)", "וישב", "עליהם", "את", "אונם", "וברעתם", "יצמיתם", "ולא", "הספיקו", "לומר", "יצמיתם", "ה'", "אלהינו", "עד", "שבאו", "נכרים", "וכבשום", "וכן", "בשניה"]

def words : List String := paragraph11 ++ paragraph12
abbrev fitsDay (deleterious inauspicious : Bool) := deleterious == inauspicious
abbrev marks (a b c d e : Bool) : Nat := (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) + (if d then 1 else 0) + (if e then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «yehoyariv» then decide ((words.drop 29).take 2 = ["יהויריב", "היתה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «yehoyariv» = true ∧
     (words.drop 3).take 7 = ["מגלגלין", "זכות", "ליום", "זכאי", "וחובה", "ליום", "חייב"]) ∧
    (fitsDay true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «yehoyariv» = true ∧
     (words.drop 27).take 4 = ["ומשמרתה", "של", "יהויריב", "היתה"]) ∧
    (marks true true true true true = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DestructionOnTheDayOfGuilt

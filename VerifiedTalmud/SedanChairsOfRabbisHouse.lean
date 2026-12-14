import VerifiedTalmud.Catalog
/-! 122a:1–2. The first flag says the sedan chair has the status of a vessel, the second that it takes two men to carry. The sedan chairs of Rabbi Yehuda HaNasi’s house may be moved on Shabbat. Like those of your father’s house: large ones, which still may be moved, as Tosafot explain. -/
namespace Talmud.SedanChairsOfRabbisHouse
open Catalog

def paragraph1 : List String := ["א\"ל", "כאותן", "של", "בית", "אביך"]
def paragraph2 : List String := ["ואמר", "ר'", "אבא", "בר", "כהנא", "אמר", "ר'", "חנינא", "קרונות", "של", "בית", "רבי", "מותר", "לטלטלן", "בשבת", "א\"ל", "ר'", "זירא", "בניטלין", "באדם", "אחד", "או", "בשני", "בני", "אדם", "א\"ל", "כאותן", "של", "בית", "אביך"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayMove (vesselStatus carriedByTwo : Bool) : Bool := vesselStatus

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-kahana» then decide ((words.drop 5).take 5 = ["ואמר", "ר'", "אבא", "בר", "כהנא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 10).take 4 = ["אמר", "ר'", "חנינא", "קרונות"]) else
  if p = «rav-zera» then decide ((words.drop 20).take 3 = ["א\"ל", "ר'", "זירא"]) else
  if p = «rabi» then decide ((words.drop 14).take 3 = ["של", "בית", "רבי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 13).take 7 = ["קרונות", "של", "בית", "רבי", "מותר", "לטלטלן", "בשבת"]) ∧
    (mayMove true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (x : Bool) :
    (inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 1).take 4 = ["כאותן", "של", "בית", "אביך"]) ∧
    (mayMove true true = true ∧ mayMove false true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.SedanChairsOfRabbisHouse

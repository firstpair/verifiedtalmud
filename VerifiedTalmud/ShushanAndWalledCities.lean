import VerifiedTalmud.Catalog
/-! 2b:18–19. The first flag marks Shushan, the second the miracle there. The first flag marks a city walled from Joshua’s time, the second one walled only from Ahasuerus’s; only the first reads as walled. The Hebrew spells אחשורוש, the catalog אחשוורוש. -/
namespace Talmud.ShushanAndWalledCities
open Catalog

def paragraph18 : List String := ["אמר", "רבא", "ואמרי", "לה", "כדי", "שאני", "שושן", "הואיל", "ונעשה", "בה", "נס"]
def paragraph19 : List String := ["בשלמא", "לתנא", "דידן", "היינו", "דכתיב", "(אסתר", "ט,", "כח)", "מדינה", "ומדינה", "ועיר", "ועיר", "מדינה", "ומדינה", "לחלק", "בין", "מוקפין", "חומה", "מימות", "יהושע", "בן", "נון", "למוקפת", "חומה", "מימות", "אחשורוש"]

def words : List String := paragraph18 ++ paragraph19
abbrev readsOnFifteenth (shushan miracleThere : Bool) := shushan && miracleThere
abbrev readsAsWalled (walledByJoshua onlyByAhasuerus : Bool) := walledByJoshua && !onlyByAhasuerus

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "ואמרי"]) else
  if p = «joshua» then decide ((words.drop 29).take 4 = ["מימות", "יהושע", "בן", "נון"]) else
  if p = «ahasuerus» then decide ((words.drop 35).take 2 = ["מימות", "אחשורוש"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «joshua» = true ∧
     inPassage «ahasuerus» = true ∧
     (words.drop 5).take 6 = ["שאני", "שושן", "הואיל", "ונעשה", "בה", "נס"]) ∧
    (readsOnFifteenth true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (j : Bool) :
    (inPassage «rava» = true ∧
     inPassage «joshua» = true ∧
     inPassage «ahasuerus» = true ∧
     (words.drop 25).take 10 = ["לחלק", "בין", "מוקפין", "חומה", "מימות", "יהושע", "בן", "נון", "למוקפת", "חומה"]) ∧
    (readsAsWalled j true = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.ShushanAndWalledCities

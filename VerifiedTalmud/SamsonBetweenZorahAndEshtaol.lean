import VerifiedTalmud.Catalog
/-! 9b:22–24. Two verses are compared, one about Samson and one about the bell on the priestly robe, because their words share a root. Rabbi Yitzḥak of the school of Rabbi Ami, who says this, has no catalog entry. Zorah and Eshtaol are read as two great mountains. Paragraph 24 only introduces Rabbi Ḥama son of Rabbi Ḥanina, whose statement follows on the next page. -/
namespace Talmud.SamsonBetweenZorahAndEshtaol
open Catalog

def paragraph22 : List String := ["לפעמו", "במחנה", "דן", "א\"ר", "יצחק", "דבי", "רבי", "אמי", "מלמד", "שהיתה", "שכינה", "מקשקשת", "לפניו", "כזוג", "כתיב", "הכא", "לפעמו", "במחנה", "דן", "וכתיב", "התם", "(שמות", "כח,", "לד)", "פעמון", "ורימון"]
def paragraph23 : List String := ["בין", "צרעה", "ובין", "אשתאול", "אמר", "ר'", "אסי", "צרעה", "ואשתאול", "שני", "הרים", "גדולים", "היו", "ועקרן", "שמשון", "וטחנן", "זה", "בזה"]
def paragraph24 : List String := ["(שופטים", "יג,", "ה)", "והוא", "יחל", "להושיע", "את", "ישראל", "אמר", "רבי", "חמא", "ברבי", "חנינא"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24
abbrev likeABell (sharedRoot : Bool) (versesCompared : Nat) := sharedRoot && decide (versesCompared = 2)
abbrev mountains : List String := ["צרעה", "אשתאול"]
abbrev uprooter (count : Nat) : Option Person := if count = mountains.length then some «samson» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 32).take 3 = ["אסי", "צרעה", "ואשתאול"]) else
  if p = «samson» then decide ((words.drop 40).take 1 = ["שמשון"]) else
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 54).take 3 = ["חמא", "ברבי", "חנינא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «samson» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 9).take 5 = ["שהיתה", "שכינה", "מקשקשת", "לפניו", "כזוג"] ∧
     (words.drop 24).take 2 = ["פעמון", "ורימון"]) ∧
    (likeABell r 2 = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-assi» = true ∧
     inPassage «samson» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 35).take 9 = ["שני", "הרים", "גדולים", "היו", "ועקרן", "שמשון", "וטחנן", "זה", "בזה"]) ∧
    (mountains.length = 2 ∧ uprooter 2 = some «samson») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SamsonBetweenZorahAndEshtaol

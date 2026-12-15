import VerifiedTalmud.Catalog
/-! 38a:10–11. The flags mark a human minter and coins struck with one seal. A person’s coins from one seal are all alike; God stamps every person with the seal of Adam and none is like another. The flags mark a face like one’s own and real ownership. If faces were alike a man could claim another’s house or wife as his own; since they differ, he can claim only what is his. -/
namespace Talmud.StampedWithTheSealOfAdam
open Catalog

def paragraph10 : List String := ["ולהגיד", "גדולתו", "כו':", "תנו", "רבנן", "להגיד", "גדולתו", "של", "מלך", "מלכי", "המלכים", "הקדוש", "ברוך", "הוא", "שאדם", "טובע", "כמה", "מטבעות", "בחותם", "אחד", "וכולן", "דומין", "זה", "לזה", "אבל", "הקדוש", "ברוך", "הוא", "טובע", "כל", "אדם", "בחותמו", "של", "אדם", "הראשון", "ואין", "אחד", "מהן", "דומה", "לחבירו", "שנא'", "(איוב", "לח,", "יד)", "תתהפך", "כחומר", "חותם", "ויתיצבו", "כמו", "לבוש"]
def paragraph11 : List String := ["ומפני", "מה", "אין", "פרצופיהן", "דומין", "זה", "לזה", "שלא", "יראה", "אדם", "דירה", "נאה", "ואשה", "נאה", "ויאמר", "שלי", "היא", "שנאמר", "(איוב", "לח,", "טו)", "וימנע", "מרשעים", "אורם", "וזרוע", "רמה", "תשבר"]

def words : List String := paragraph10 ++ paragraph11
abbrev allAlike (byHuman sameSeal : Bool) := byHuman && sameSeal
abbrev mightClaim (sameFace ownsIt : Bool) := ownsIt || sameFace

def inPassage (p : Person) : Bool :=
  if p = «adam» then decide ((words.drop 33).take 2 = ["אדם", "הראשון"]) else
  false

theorem textualCase (h s : Bool) :
    (inPassage «adam» = true ∧
     (words.drop 25).take 15 = ["הקדוש", "ברוך", "הוא", "טובע", "כל", "אדם", "בחותמו", "של", "אדם", "הראשון", "ואין", "אחד", "מהן", "דומה", "לחבירו"]) ∧
    (allAlike true true = true ∧ allAlike false s = false ∧ allAlike h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

theorem consequence (o : Bool) :
    (inPassage «adam» = true ∧
     (words.drop 57).take 10 = ["שלא", "יראה", "אדם", "דירה", "נאה", "ואשה", "נאה", "ויאמר", "שלי", "היא"]) ∧
    (mightClaim false o = o ∧ mightClaim true false = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.StampedWithTheSealOfAdam

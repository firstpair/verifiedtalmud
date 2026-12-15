import VerifiedTalmud.Catalog
/-! 30a:22–23. The first flag marks a Shabbat after Purim, the second one immediately adjacent to it. The third Shabbat is the one right after Purim; Rabbi Ḥama son of Rabbi Ḥanina says the one before the New Moon of Nisan. The first flag marks the New Moon of Nisan falling on Shabbat, the second its falling midweek. Each statement covers one case, so they do not disagree. -/
namespace Talmud.ThirdShabbatAfterPurim
open Catalog

def paragraph22 : List String := ["בשלישית", "פרה", "אדומה", "וכו':", "תנו", "רבנן", "איזו", "היא", "שבת", "שלישית", "כל", "שסמוכה", "לפורים", "מאחריה", "איתמר", "ר'", "חמא", "בר'", "חנינא", "אמר", "שבת", "הסמוכה", "לר\"ח", "ניסן"]
def paragraph23 : List String := ["ולא", "פליגי", "הא", "דאיקלע", "ר\"ח", "ניסן", "בשבת", "הא", "דאיקלע", "באמצע", "שבת:"]

def words : List String := paragraph22 ++ paragraph23
abbrev isThird (afterPurim adjacent : Bool) : Bool := afterPurim && adjacent
abbrev noDispute (nisanOnShabbat midweek : Bool) : Bool := nisanOnShabbat || midweek

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 16).take 3 = ["חמא", "בר'", "חנינא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 10).take 4 = ["כל", "שסמוכה", "לפורים", "מאחריה"]) ∧
    (isThird true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 31).take 4 = ["הא", "דאיקלע", "באמצע", "שבת:"]) ∧
    (noDispute true m = true ∧ noDispute false true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ThirdShabbatAfterPurim

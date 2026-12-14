import VerifiedTalmud.Catalog
/-! 127b:17–19. The first flag records that the Levite took his tithe before the priest’s teruma, the second that the grain was still in stalks. Then the tithe is exempt from great teruma. Rav Pappa asks Abaye; grain in the pile has become grain liable to teruma, grain in stalks has not. -/
namespace Talmud.TitheTakenFromStalksBeforeTeruma
open Catalog

def paragraph17 : List String := ["וכי", "הא)", "דא\"ר", "אבהו", "אר\"ל", "מעשר", "ראשון", "שהקדימו", "בשבולין", "פטור", "מתרומה", "גדולה", "שנא'", "(במדבר", "יח,", "כו)", "והרמותם", "ממנו", "תרומת", "ה'", "מעשר", "מן", "המעשר", "מעשר", "מן", "המעשר", "אמרתי", "לך", "ולא", "תרומה", "גדולה", "ותרומת", "מעשר", "מן", "המעשר"]
def paragraph18 : List String := ["א\"ל", "רב", "פפא", "לאביי", "א\"ה", "אפי'", "הקדימו", "בכרי", "נמי", "ליפטר", "א\"ל", "עליך", "אמר", "קרא", "(במדבר", "יח,", "כט)", "מכל", "מתנותיכם", "תרימו", "וגו'"]
def paragraph19 : List String := ["ומה", "ראית", "האי", "אידגן", "והאי", "לא", "אידגן:"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev exemptFromTeruma (leviteFirst inStalks : Bool) := leviteFirst && inStalks

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 3).take 1 = ["אבהו"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 4).take 1 = ["אר\"ל"]) else
  if p = «rav-pappa» then decide ((words.drop 36).take 3 = ["רב", "פפא", "לאביי"]) else
  if p = «abaye» then decide ((words.drop 37).take 2 = ["פפא", "לאביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 7 = ["מעשר", "ראשון", "שהקדימו", "בשבולין", "פטור", "מתרומה", "גדולה"]) ∧
    (exemptFromTeruma true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 56).take 5 = ["ומה", "ראית", "האי", "אידגן", "והאי"]) ∧
    (exemptFromTeruma true false = false ∧ exemptFromTeruma false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TitheTakenFromStalksBeforeTeruma

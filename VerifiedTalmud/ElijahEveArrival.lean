import VerifiedTalmud.Catalog
/-! 13a:7–8. The flag records that people were found to eat them. The reply reports a search that found none. The flags mark the eve of Shabbat and the eve of a festival. The assurance excludes both. -/
namespace Talmud.ElijahEveArrival
open Catalog

def paragraph7 : List String := ["אמרו", "לו", "טהורות", "לא", "ישרפו", "שמא", "ימצאו", "להן", "אוכלין", "אמר", "להן", "כבר", "בקשו", "ולא", "מצאו", "אמרו", "לו", "שמא", "חוץ", "לחומה", "לנו"]
def paragraph8 : List String := ["אמר", "להם", "לדבריכם", "אף", "תלויות", "לא", "ישרפו", "שמא", "יבא", "אליהו", "ויטהרם", "אמרו", "לו", "כבר", "מובטח", "להן", "לישראל", "שאין", "אליהו", "בא", "לא", "בערבי", "שבתות", "ולא", "בערבי", "ימים", "טובים", "מפני", "הטורח"]

def words : List String := paragraph7 ++ paragraph8
abbrev burn (eatersFound : Bool) := !eatersFound
abbrev mayCome (eveShabbat eveFestival : Bool) := !eveShabbat && !eveFestival

def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 30).take 1 = ["אליהו"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «elijah» = true ∧
     (words.drop 11).take 4 = ["כבר", "בקשו", "ולא", "מצאו"]) ∧
    (burn f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s f : Bool) :
    (inPassage «elijah» = true ∧
     (words.drop 38).take 10 = ["שאין", "אליהו", "בא", "לא", "בערבי", "שבתות", "ולא", "בערבי", "ימים", "טובים"]) ∧
    (mayCome s f = true ↔ s = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.ElijahEveArrival

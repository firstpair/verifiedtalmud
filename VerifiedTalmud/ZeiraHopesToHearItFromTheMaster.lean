import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 48a:8–9. The flags mark that he goes up to Eretz Yisrael and that he finds Rabbi Elazar there. Only both let him learn the ruling from its author. Rav Yitzḥak bar Naḥmani (so titled here) reports in Rabbi Elazar’s name that the halakha follows Rabbi Yosei ben Kifar, who cited Rabbi Eliezer. The flags mark that the whole chapter states “one day” and that this ruling does not. The contrast is why he said it stands to reason, not that it is the halakha. -/
namespace Talmud.ZeiraHopesToHearItFromTheMaster
open Catalog

def paragraph8 : List String := ["אמר", "רב", "יצחק", "בר", "נחמני", "א\"ר", "אלעזר", "הלכה", "כר'", "יוסי", "בן", "כיפר", "שאמר", "משום", "ר'", "אליעזר", "א\"ר", "זירא", "אזכה", "ואיסק", "ואגמר", "לשמעתא", "מפומיה", "דמרא"]
def paragraph9 : List String := ["כי", "סליק", "אשכחיה", "לר'", "אלעזר", "אמר", "ליה", "אמרת", "הלכה", "כרבי", "יוסי", "בן", "כיפר", "אמר", "ליה", "מסתברא", "אמרי", "מדכוליה", "פירקין", "תני", "יום", "אחד", "והכא", "לא", "קתני", "שמע", "מינה", "מסתברא", "כותיה:"]

def words : List String := paragraph8 ++ paragraph9
abbrev learnedFromSource (ascends meetsHim : Bool) : Bool := ascends && meetsHim
abbrev reasonedRuling (chapterSaysOneDay hereOmits : Bool) : Bool := chapterSaysOneDay && hereOmits

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-nahmani» then decide ((words.drop 2).take 3 = ["יצחק", "בר", "נחמני"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 6).take 1 = ["אלעזר"]) else
  if p = «rabbi-yose-b-kippar» then decide ((words.drop 9).take 3 = ["יוסי", "בן", "כיפר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 15).take 1 = ["אליעזר"]) else
  if p = «rav-zera» then decide ((words.drop 17).take 1 = ["זירא"]) else
  false

theorem textualCase (a m : Bool) :
    (inPassage «rabbi-yitzhak-b-nahmani» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-kippar» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 18).take 6 = ["אזכה", "ואיסק", "ואגמר", "לשמעתא", "מפומיה", "דמרא"]) ∧
    (learnedFromSource a m = true ↔ a = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> decide

theorem consequence (c h : Bool) :
    (inPassage «rabbi-yitzhak-b-nahmani» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-kippar» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 41).take 8 = ["מדכוליה", "פירקין", "תני", "יום", "אחד", "והכא", "לא", "קתני"]) ∧
    (reasonedRuling c h = true ↔ c = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> decide

end Talmud.ZeiraHopesToHearItFromTheMaster

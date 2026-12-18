import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 97b:15–17. The first flag marks the view that redemption depends on repentance. Rabbi Yehoshua reads his verses as promising redemption without a condition. -/
namespace Talmud.RedemptionWithOrWithoutRepentance
open Catalog

def paragraph15 : List String := ["תניא", "אידך", "ר'", "אליעזר", "אומר", "אם", "ישראל", "עושין", "תשובה", "נגאלין", "שנאמר", "(ירמיהו", "ג,", "כב)", "שובו", "בנים", "שובבים", "ארפא", "משובותיכם", "אמר", "לו", "רבי", "יהושע", "והלא", "כבר", "נאמר", "(ישעיהו", "נב,", "ג)", "חנם", "נמכרתם", "ולא", "בכסף", "תגאלו", "חנם", "נמכרתם", "בעבודת", "כוכבים", "ולא", "בכסף", "תגאלו", "לא", "בתשובה", "ומעשים", "טובים"]
def paragraph16 : List String := ["אמר", "לו", "רבי", "אליעזר", "לר'", "יהושע", "והלא", "כבר", "נאמר", "(מלאכי", "ג,", "ז)", "שובו", "אלי", "ואשובה", "אליכם", "אמר", "ליה", "רבי", "יהושע", "והלא", "כבר", "נאמר", "(ירמיהו", "ג,", "יד)", "כי", "אנכי", "בעלתי", "בכם", "ולקחתי", "אתכם", "אחד", "מעיר", "ושנים", "ממשפחה", "והבאתי", "אתכם", "ציון"]
def paragraph17 : List String := ["אמר", "לו", "ר'", "אליעזר", "והלא", "כבר", "נאמר", "(ישעיהו", "ל,", "טו)", "בשובה", "ונחת", "תושעון", "אמר", "לו", "ר'", "יהושע", "לרבי", "אליעזר", "והלא", "כבר", "נאמר", "(ישעיהו", "מט,", "ז)", "כה", "אמר", "ה'", "גואל", "ישראל", "וקדושו", "לבזה", "נפש", "למתעב", "גוי", "לעבד", "מושלים"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev redeemed (needsRepentance repented : Bool) := repented || !needsRepentance

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 2 = ["אליעזר", "אומר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 21).take 2 = ["רבי", "יהושע"]) else
  false


def participant (p : Person) : Bool :=
  if p = «jeremiah» then decide ((paragraph15.drop 11).take 3 = ["(ירמיהו", "ג,", "כב)"]) else
  if p = «isaiah» then decide ((paragraph15.drop 26).take 3 = ["(ישעיהו", "נב,", "ג)"]) else
  if p = «malachi» then decide ((paragraph16.drop 9).take 3 = ["(מלאכי", "ג,", "ז)"]) else
  false

theorem textualCase (r : Bool) :
    (participant «jeremiah» = true ∧
     participant «isaiah» = true ∧
     participant «malachi» = true) ∧
    ((inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 5).take 5 = ["אם", "ישראל", "עושין", "תשובה", "נגאלין"]) ∧
    (redeemed true r = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (participant «jeremiah» = true ∧
     participant «isaiah» = true ∧
     participant «malachi» = true) ∧
    ((inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 75).take 6 = ["ולקחתי", "אתכם", "אחד", "מעיר", "ושנים", "ממשפחה"]) ∧
    (redeemed false r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RedemptionWithOrWithoutRepentance

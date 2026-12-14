import VerifiedTalmud.Catalog
/-! 13b:8–11. The first flag records that the hand went below the navel, the second that the mishna’s words are a ruling rather than a curse; Rav Huna is cited as one who cut off a hand. His words are read as law, applying to one who puts his hand below the navel; a hand above it is not severed. -/
namespace Talmud.HandBelowTheNavel
open Catalog

def paragraph8 : List String := ["באנשים", "תקצץ", "איבעיא", "להו", "דינא", "תנן", "או", "לטותא", "תנן", "דינא", "תנן", "כי", "הא", "דרב", "הונא", "קץ", "ידא", "או", "לטותא", "תנן"]
def paragraph9 : List String := ["ת\"ש", "דתניא", "רבי", "טרפון", "אומר", "יד", "לאמה", "תקצץ", "ידו", "על", "טבורו", "אמרו", "לו", "ישב", "לו", "קוץ", "בכריסו", "לא", "יטלנו", "א\"ל", "לא", "אמר", "להן", "מוטב", "תבקע", "כריסו", "ואל", "ירד", "לבאר", "שחת"]
def paragraph10 : List String := ["אי", "אמרת", "בשלמא", "דינא", "תנן", "היינו", "דאמרי", "והלא", "כריסו", "נבקעת", "אלא", "אי", "אמרת", "לטותא", "תנן", "מאי", "כריסו", "נבקעת", "אלא", "מאי", "דינא", "תנן", "לא", "סגי", "דלאו", "על", "טבורו"]
def paragraph11 : List String := ["אלא", "ה\"ק", "רבי", "טרפון", "כל", "המכניס", "ידו", "למטה", "מטבורו", "תקצץ", "אמרו", "לו", "לרבי", "טרפון", "ישב", "לו", "קוץ", "בכריסו", "לא", "יטלנו", "אמר", "להן", "לא", "והלא", "כריסו", "נבקעת", "אמר", "להן", "מוטב", "תבקע", "כריסו", "ואל", "ירד", "לבאר", "שחת"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev handSevered (belowNavel asLaw : Bool) := belowNavel && asLaw

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 13).take 3 = ["דרב", "הונא", "קץ"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 22).take 3 = ["רבי", "טרפון", "אומר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 9).take 8 = ["דינא", "תנן", "כי", "הא", "דרב", "הונא", "קץ", "ידא"]) ∧
    (handSevered true l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 81).take 6 = ["כל", "המכניס", "ידו", "למטה", "מטבורו", "תקצץ"]) ∧
    (handSevered true true = true ∧ handSevered false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandBelowTheNavel

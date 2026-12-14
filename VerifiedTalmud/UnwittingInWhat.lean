import VerifiedTalmud.Catalog
/-! 69a:3–4. Rabbi Yoḥanan does. Reish Lakish requires unawareness of both the prohibition and karet, and Rava gives his source. Rabbi Shimon ben Elazar in the name of Rabbi Shimon: only one who would have desisted had he known brings it. -/
namespace Talmud.UnwittingInWhat
open Catalog

def paragraph3 : List String := ["ורבנן", "שגגה", "במאי", "רבי", "יוחנן", "אמר", "כיון", "ששגג", "בכרת", "אף", "על", "פי", "שהזיד", "בלאו", "וריש", "לקיש", "אמר", "עד", "שישגוג", "בלאו", "וכרת", "אמר", "רבא", "מאי", "טעמא", "דרשב\"ל", "אמר", "קרא", "(ויקרא", "ד,", "ב)", "אשר", "לא", "תעשינה", "(בשגגה)", "ואשם", "עד", "שישגוג", "בלאו", "וכרת", "שבה"]
def paragraph4 : List String := ["ורבי", "יוחנן", "האי", "קרא", "דרשב\"ל", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לכדתניא", "(ויקרא", "ד,", "כז)", "מעם", "הארץ", "פרט", "למומר", "רבי", "שמעון", "בן", "אלעזר", "אומר", "משום", "רבי", "שמעון", "אשר", "לא", "תעשינה", "(בשגגה)", "ואשם", "השב", "מידיעתו", "מביא", "קרבן", "על", "שגגתו", "לא", "שב", "מידיעתו", "אינו", "מביא", "קרבן", "על", "שגגתו:"]

def words : List String := paragraph3 ++ paragraph4
abbrev inadvertent (unawareOfProhibition unawareOfKaret lakishView : Bool) := unawareOfKaret && (unawareOfProhibition || !lakishView)
abbrev brings (wouldDesist : Bool) := wouldDesist

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 3 = ["רבי", "יוחנן", "אמר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 14).take 2 = ["וריש", "לקיש"]) else
  if p = «rava» then decide ((words.drop 21).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 59).take 4 = ["רבי", "שמעון", "בן", "אלעזר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 64).take 3 = ["משום", "רבי", "שמעון"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 8 = ["כיון", "ששגג", "בכרת", "אף", "על", "פי", "שהזיד", "בלאו"]) ∧
    (inadvertent false true l = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 78).take 8 = ["לא", "שב", "מידיעתו", "אינו", "מביא", "קרבן", "על", "שגגתו:"]) ∧
    (brings w = false ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.UnwittingInWhat

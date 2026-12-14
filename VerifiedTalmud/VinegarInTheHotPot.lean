import VerifiedTalmud.Catalog
/-! 40b:8–10. The flag marks a dish containing vinegar or brine, the one exception he states. The first flag marks vinegar by itself and the second a mixture. The answer limits his rule to vinegar by itself. -/
namespace Talmud.VinegarInTheHotPot
open Catalog

def paragraph8 : List String := ["א\"ר", "חסדא", "רבי", "יהודה", "היא", "דתנן", "האילפס", "והקדירה", "שהעבירן", "מרותחין", "לא", "יתן", "לתוכן", "תבלין", "אבל", "נותן", "לתוך", "הקערה", "או", "לתוך", "התמחוי", "רבי", "יהודה", "אומר", "לכל", "הוא", "נותן", "חוץ", "מדבר", "שיש", "בו", "חומץ", "וציר"]
def paragraph9 : List String := ["ונוקמה", "כר'", "יוסי", "(דתנן)", "ר'", "יוסי", "אומר", "שורן", "בחומץ", "וחומץ", "צומתן"]
def paragraph10 : List String := ["כי", "אשמעינן", "ליה", "לרבי", "יוסי", "הני", "מילי", "דאיתיה", "בעיניה", "אבל", "על", "ידי", "תערובת", "לא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev mayAdd (hasVinegar : Bool) := !hasVinegar
abbrev binds (alone mixed : Bool) := alone && !mixed

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 4 = ["חסדא", "רבי", "יהודה", "היא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 4 = ["רבי", "יהודה", "אומר", "לכל"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 38).take 3 = ["יוסי", "אומר", "שורן"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 24).take 9 = ["לכל", "הוא", "נותן", "חוץ", "מדבר", "שיש", "בו", "חומץ", "וציר"]) ∧
    (mayAdd v = true ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 53).take 5 = ["אבל", "על", "ידי", "תערובת", "לא"]) ∧
    (binds a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.VinegarInTheHotPot

import VerifiedTalmud.Catalog
/-! 40a:7–9. Code 1 is the value of the victim, the first opinion; code 2 the value of the one liable, the opinion of Rabbi Yishmael son of Rabbi Yoḥanan ben Beroka. The first flag marks Rav Pappa’s reading, under which all agree; on the earlier reading only Rabbi Yishmael’s side held so. -/
namespace Talmud.RansomByWhoseValue
open Catalog

def paragraph7 : List String := ["א\"ר", "חסדא", "ר'", "ישמעאל", "בנו", "של", "ר'", "יוחנן", "בן", "ברוקה", "היא", "דתניא", "(שמות", "כא,", "ל)", "ונתן", "פדיון", "נפשו", "דמי", "ניזק", "ר'", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה", "אומר", "דמי", "מזיק"]
def paragraph8 : List String := ["מאי", "לאו", "בהא", "קמיפלגי", "דרבנן", "סברי", "כופרא", "ממונא", "הוא", "ור'", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה", "סבר", "כופרא", "כפרה"]
def paragraph9 : List String := ["א\"ר", "פפא", "לא", "דכ\"ע", "כופרא", "כפרה", "הוא", "והכא", "בהא", "קמיפלגי", "רבנן", "סברי", "בדניזק", "שיימינן", "ורבי", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה", "סבר", "בדמזיק", "שיימינן"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev valuedBy (followsYishmael : Bool) : Nat := if followsYishmael then 2 else 1
abbrev atonement (pappa followsYishmael : Bool) := pappa || followsYishmael

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 4 = ["חסדא", "ר'", "ישמעאל", "בנו"]) else
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 3).take 8 = ["ישמעאל", "בנו", "של", "ר'", "יוחנן", "בן", "ברוקה", "היא"]) else
  if p = «rav-pappa» then decide ((words.drop 52).take 2 = ["פפא", "לא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 15).take 5 = ["ונתן", "פדיון", "נפשו", "דמי", "ניזק"]) ∧
    (valuedBy false = 1 ∧ valuedBy true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 55).take 6 = ["כופרא", "כפרה", "הוא", "והכא", "בהא", "קמיפלגי"]) ∧
    (atonement true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RansomByWhoseValue

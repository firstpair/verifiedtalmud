import VerifiedTalmud.Catalog
/-! 86b:10–11. The Sages use the disjunction. Rabbi Yehuda reads the singular possessive as sufficient. Track applicability to either kind alone. The Sages cite the next verse to deny that the possessive forces a singular reading. Restrict the alternatives to the two proposed sources. -/
namespace Talmud.WhichWordSeparatesBirdAndBeast
open Catalog

def paragraph10 : List String := ["אמרו", "לו", "הרי", "הוא", "אומר", "(ויקרא", "יז,", "יד)", "כי", "נפש", "כל", "בשר", "דמו", "בנפשו", "הוא", "מאי", "קא", "מהדרי", "לי", "הכי", "קאמרי", "ליה", "רבנן", "האי", "או", "מיבעי", "ליה", "לחלק"]
def paragraph11 : List String := ["ור'", "יהודה", "לחלק", "מדמו", "נפקא", "ורבנן", "דמו", "טובא", "משמע", "דכתיב", "כי", "נפש", "כל", "בשר", "דמו", "בנפשו", "הוא"]

def words : List String := paragraph10 ++ paragraph11
abbrev independent (usesOr singularBlood : Bool) := usesOr || singularBlood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 28).take 2 = ["ור'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 5 = ["האי", "או", "מיבעי", "ליה", "לחלק"] ∧
     (words.drop 28).take 5 = ["ור'", "יהודה", "לחלק", "מדמו", "נפקא"]) ∧
    (independent true false = true ∧ independent false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 33).take 12 = ["ורבנן", "דמו", "טובא", "משמע", "דכתיב", "כי", "נפש", "כל", "בשר", "דמו", "בנפשו", "הוא"]) ∧
    (independent o false = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.WhichWordSeparatesBirdAndBeast

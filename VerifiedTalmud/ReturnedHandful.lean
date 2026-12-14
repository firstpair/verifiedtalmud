import VerifiedTalmud.Catalog
/-! 7a:4–7. A true flag marks a heaped bowl, which the objection to Rav Amram rules out. Rabbi Yirmeya’s suggestion depends on whether a handful may be taken from a vessel on the ground. Rabbi Zeira replies that this is an open question. -/
namespace Talmud.ReturnedHandful
open Catalog

def paragraph4 : List String := ["רב", "עמרם", "אמר", "כגון", "שהחזירו", "לביסא", "גדושה"]
def paragraph5 : List String := ["ומקמץ", "היכי", "קמץ", "אלא", "כגון", "שהחזירו", "לביסא", "טפופה"]
def paragraph6 : List String := ["וכיון", "דקמץ", "ליה", "עבד", "ליה", "גומא", "כי", "מהדר", "לגוויה", "דמנא", "קא", "מהדר", "ליה", "מכי", "מהדר", "ליה", "מנח", "ליה", "אדפנא", "דמנא", "ומניד", "ליה", "ונפל", "ממילא", "דנעשה", "כמי", "שהחזירו", "הקוף"]
def paragraph7 : List String := ["א\"ל", "רבי", "ירמיה", "לר'", "זירא", "ולוקמה", "כגון", "שהחזירו", "לכלי", "המונח", "על", "גבי", "קרקע", "אלא", "ש\"מ", "קומצין", "מכלי", "שעל", "גבי", "קרקע", "(א\"ל)", "קא", "נגעת", "בבעיא", "דאיבעיא", "לן", "דרבי", "אבימי", "תני", "מנחות", "בי", "רב", "חסדא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev canTake (heaped : Bool) := !heaped
abbrev sanctifies (onGround groundValid : Bool) := !onGround || groundValid

def inPassage (p : Person) : Bool :=
  if p = «rav-amram» then decide ((words.drop 1).take 1 = ["עמרם"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 45).take 1 = ["ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 47).take 1 = ["זירא"]) else
  if p = «avimi» then decide ((words.drop 70).take 2 = ["אבימי", "תני"]) else
  if p = «rav-chisda» then decide ((words.drop 75).take 1 = ["חסדא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-amram» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «avimi» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 3).take 4 = ["כגון", "שהחזירו", "לביסא", "גדושה"] ∧
     (words.drop 10).take 5 = ["אלא", "כגון", "שהחזירו", "לביסא", "טפופה"]) ∧
    (canTake h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-amram» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «avimi» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 48).take 8 = ["ולוקמה", "כגון", "שהחזירו", "לכלי", "המונח", "על", "גבי", "קרקע"]) ∧
    (sanctifies true g = false ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.ReturnedHandful

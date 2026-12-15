import VerifiedTalmud.Catalog
/-! 12a:10–11. The first flag marks a consecrated animal, the second that it died. By Torah law misuse no longer applies once it died. Same flags. Rav Ḥisda asks where their sanctity went: on his view it remains whether or not the animal died. -/
namespace Talmud.DeadSacrificesAndMisuse
open Catalog

def paragraph10 : List String := ["אמר", "עולא", "א\"ר", "יוחנן", "קדשים", "שמתו", "יצאו", "מידי", "מעילה", "דבר", "תורה"]
def paragraph11 : List String := ["יתיב", "עולא", "וקאמר", "להא", "שמעתא", "א\"ל", "רב", "חסדא", "מאן", "שמע", "לך", "ולר'", "יוחנן", "רבך", "[וכי]", "קדושה", "שבהן", "להיכן", "הלכה"]

def words : List String := paragraph10 ++ paragraph11
abbrev torahMisuse (consecrated died : Bool) : Bool := consecrated && !died
abbrev sanctityRemains (consecrated died : Bool) : Bool := consecrated

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["אמר", "עולא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rav-chisda» then decide ((words.drop 16).take 3 = ["א\"ל", "רב", "חסדא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 4).take 7 = ["קדשים", "שמתו", "יצאו", "מידי", "מעילה", "דבר", "תורה"]) ∧
    (torahMisuse true d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 26).take 4 = ["קדושה", "שבהן", "להיכן", "הלכה"]) ∧
    (sanctityRemains true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DeadSacrificesAndMisuse

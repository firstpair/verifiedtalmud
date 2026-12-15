import VerifiedTalmud.Catalog
/-! 23a:11–12. The first flag marks a tree the gentiles took from Jerusalem, the second that it is an acacia. Each such acacia will be returned, from Isaiah 41:19 read with Zion as the wilderness. The first flag marks one who studies Torah, the second that he teaches it. One who studies but does not teach is a myrtle in the wilderness, whose fragrance no one enjoys. -/
namespace Talmud.AcaciasReturnedToJerusalem
open Catalog

def paragraph11 : List String := ["א\"ר", "יוחנן", "כל", "שיטה", "ושיטה", "שנטלו", "נכרים", "מירושלים", "עתיד", "הקב\"ה", "להחזירן", "לה", "שנאמר", "(ישעיהו", "מא,", "יט)", "אתן", "במדבר", "ארז", "שטה", "ואין", "מדבר", "אלא", "ירושלים", "שנאמר", "(ישעיהו", "סד,", "ט)", "ציון", "מדבר", "היתה", "וגו'"]
def paragraph12 : List String := ["ואמר", "רבי", "יוחנן", "כל", "הלומד", "תורה", "ואינו", "מלמדה", "דומה", "להדס", "במדבר", "איכא", "דאמרי", "כל", "הלומד", "תורה", "ומלמדה", "במקום", "שאין", "ת\"ח", "דומה", "להדס", "במדבר", "דחביב"]

def words : List String := paragraph11 ++ paragraph12
abbrev restored (takenFromJerusalem acacia : Bool) : Bool := takenFromJerusalem && acacia
abbrev myrtleInWilderness (studies teaches : Bool) : Bool := studies && !teaches

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 33).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 6 = ["כל", "שיטה", "ושיטה", "שנטלו", "נכרים", "מירושלים"]) ∧
    (restored true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 40).take 3 = ["דומה", "להדס", "במדבר"]) ∧
    (myrtleInWilderness true t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.AcaciasReturnedToJerusalem

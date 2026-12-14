import VerifiedTalmud.Catalog
/-! 122b:1–3. Had he required the first year as well, he would have said so; the first flag marks the first year, which does not matter. Ulla counts the first year whether or not the calf still suckles; the second flag marks suckling. -/
namespace Talmud.YoungCalfSucklingOrFirstYear
open Catalog

def paragraph1 : List String := ["ואמר", "ליה", "ר'", "יוחנן", "כל", "זמן", "שיונק"]
def paragraph2 : List String := ["או", "דלמא", "עולא", "בן", "שנתו", "קאמר", "בין", "יונק", "ובין", "שאינו", "יונק", "ואמר", "ליה", "ר'", "יוחנן", "בן", "שנתו", "והוא", "שיונק"]
def paragraph3 : List String := ["ת\"ש", "ר'", "יוחנן", "אמר", "כל", "זמן", "שיונק", "ואם", "איתא", "והוא", "שיונק", "מיבעי", "ליה", "ש\"מ"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev youngYohanan (firstYear suckling : Bool) := suckling
abbrev youngUlla (firstYear suckling : Bool) := firstYear

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 9).take 3 = ["עולא", "בן", "שנתו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 4 = ["יוחנן", "כל", "זמן", "שיונק"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 5 = ["כל", "זמן", "שיונק", "ואם", "איתא"]) ∧
    (youngYohanan f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 8 = ["בן", "שנתו", "קאמר", "בין", "יונק", "ובין", "שאינו", "יונק"]) ∧
    (youngUlla true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.YoungCalfSucklingOrFirstYear

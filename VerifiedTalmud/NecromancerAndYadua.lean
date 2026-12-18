import VerifiedTalmud.Catalog
/-! 65b:6–7. Speaks from the joints. It rises and sits between the joints. -/
namespace Talmud.NecromancerAndYadua
open Catalog

def paragraph6 : List String := ["ת\"ר", "בעל", "אוב", "זה", "המדבר", "בין", "הפרקים", "ומבין", "אצילי", "ידיו", "ידעוני", "זה", "המניח", "עצם", "ידוע", "בפיו", "והוא", "מדבר", "מאליו"]
def paragraph7 : List String := ["מיתיבי", "(ישעיהו", "כט,", "ד)", "והיה", "כאוב", "מארץ", "קולך", "מאי", "לאו", "דמשתעי", "כי", "אורחיה", "לא", "דסליק", "ויתיב", "בין", "הפרקים", "ומשתעי"]

def words : List String := paragraph6 ++ paragraph7
abbrev speaksFrom3299 (necromancer : Bool) : String := if necromancer then "joints" else "bone"

theorem textualCase  :
    ((words.drop 1).take 9 = ["בעל", "אוב", "זה", "המדבר", "בין", "הפרקים", "ומבין", "אצילי", "ידיו"]) ∧
    (speaksFrom3299 true = "joints") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 6 = ["לא", "דסליק", "ויתיב", "בין", "הפרקים", "ומשתעי"]) ∧
    (speaksFrom3299 true = "joints") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NecromancerAndYadua

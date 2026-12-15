import VerifiedTalmud.Catalog
/-! 38a:10. Use the catalog’s Avtinas name for the house. The coordinates represent preparation and producing the same rising smoke, in that order. Represent the two reported forms of smoke by a straight column and dispersion. -/
namespace Talmud.TwoSkillsOfTheHouseOfAvtinas
open Catalog

def words : List String := ["של", "בית", "אבטינס", "לא", "רצו", "ללמד", "על", "מעשה", "הקטורת", "ת\"ר", "בית", "אבטינס", "היו", "בקיאין", "במעשה", "הקטורת", "ולא", "רצו", "ללמד", "שלחו", "חכמים", "והביאו", "אומנין", "מאלכסנדריא", "של", "מצרים", "והיו", "יודעין", "לפטם", "כמותם", "ולא", "היו", "יודעין", "להעלות", "עשן", "כמותן", "של", "הללו", "מתמר", "ועולה", "כמקל", "של", "הללו", "מפציע", "לכאן", "ולכאן"]

abbrev craft (house : Bool) := (true,house)
abbrev smoke (rises : Bool) := if rises then "column" else "dispersed"

def inPassage (p : Person) : Bool :=
  if p = «eutinos» then decide ((words.drop 2).take 1 = ["אבטינס"]) else
  false

theorem textualCase  :
    (inPassage «eutinos» = true ∧
     (words.drop 10).take 6 = ["בית", "אבטינס", "היו", "בקיאין", "במעשה", "הקטורת"] ∧
     (words.drop 26).take 10 = ["והיו", "יודעין", "לפטם", "כמותם", "ולא", "היו", "יודעין", "להעלות", "עשן", "כמותן"]) ∧
    ((craft false).1 = (craft true).1 ∧ (craft false).2 ≠ (craft true).2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «eutinos» = true ∧
     (words.drop 36).take 10 = ["של", "הללו", "מתמר", "ועולה", "כמקל", "של", "הללו", "מפציע", "לכאן", "ולכאן"]) ∧
    (smoke (craft h).2 = "column" ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TwoSkillsOfTheHouseOfAvtinas

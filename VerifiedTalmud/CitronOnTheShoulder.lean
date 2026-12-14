import VerifiedTalmud.Catalog
/-! 36b:7. A true flag marks a citron so large that he carried it on his shoulder. The flag is false because they told him it was not beautiful. Rabbi Yosei, who reports the incident, appears only in abbreviation. -/
namespace Talmud.CitronOnTheShoulder
open Catalog

def words : List String := ["ובגדול", "כדי", "שיאחז", "כו':", "תניא", "א\"ר", "יוסי", "מעשה", "ברבי", "עקיבא", "שבא", "לבית", "הכנסת", "ואתרוגו", "על", "כתפו", "אמר", "לו", "רבי", "יהודה", "משם", "ראיה", "אף", "הם", "אמרו", "לו", "אין", "זה", "הדר:"]

abbrev oneHand (large : Bool) := !large
abbrev provesValid (approved : Bool) := approved

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 8).take 2 = ["ברבי", "עקיבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 6 = ["שבא", "לבית", "הכנסת", "ואתרוגו", "על", "כתפו"]) ∧
    (oneHand l = false ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 4 = ["אמרו", "לו", "אין", "זה"]) ∧
    (provesValid false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CitronOnTheShoulder

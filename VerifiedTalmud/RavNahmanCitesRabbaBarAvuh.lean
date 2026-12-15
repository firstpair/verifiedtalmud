import VerifiedTalmud.Catalog
/-! 57a:8. This paragraph is only the attribution line; the ruling follows in ¶9, outside this job’s range. Rav Naḥman (bar Ya’akov) reports in the name of Rabba bar Avuh, his teacher: two links. Rav Naḥman says that Rabba bar Avuh said: the source is Rabba bar Avuh. -/
namespace Talmud.RavNahmanCitesRabbaBarAvuh
open Catalog

def words : List String := ["אלא", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה"]

abbrev transmits (teacher student : String) : List String := [teacher, student]

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 5).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 0).take 4 = ["אלא", "אמר", "רב", "נחמן"]) ∧
    ((transmits "Rabba bar Avuh" "Rav Nahman").length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 4).take 4 = ["אמר", "רבה", "בר", "אבוה"]) ∧
    ((transmits "Rabba bar Avuh" "Rav Nahman").headD "" = "Rabba bar Avuh") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavNahmanCitesRabbaBarAvuh

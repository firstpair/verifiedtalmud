import VerifiedTalmud.Catalog
import VerifiedTalmud.BloodlettingDayCustoms
/-! 129a:15. Use the letter assignments of the aligned edition and check the five names against 129a:16. The letters are memory aids and need not be initials. The middle three reports state a stopping point. The two outer entries describe a prepared dish and the search for wine. -/
namespace Talmud.TheFiveLettersOfShenimsar
open Catalog

def words : List String := ["(סימן", "שנמסר)"]

def cues1730 : List (Char × Person) := [('ש',«shmuel-(amora)»),('נ',«rabbi-yochanan-b-napacha»),('מ',«rav-nachman-b-yaakov»),('ס',«rav-yosef-b-chiyya»),('ר',«rava»)]
abbrev order1730 := cues1730.map Prod.snd
def inPassage (p : Person) : Bool := [«shmuel-(amora)»,«rabbi-yochanan-b-napacha»,«rav-nachman-b-yaakov»,«rav-yosef-b-chiyya»,«rava»].contains p

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["(סימן", "שנמסר)"]) ∧
    ((cues1730.map Prod.fst = "שנמסר".toList) ∧ order1730.Nodup ∧ order1730.all Talmud.BloodlettingDayCustoms.inPassage = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["(סימן", "שנמסר)"]) ∧
    (order1730.filter Talmud.BloodlettingDayCustoms.drankUntil = [«rabbi-yochanan-b-napacha»,«rav-nachman-b-yaakov»,«rav-yosef-b-chiyya»]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFiveLettersOfShenimsar

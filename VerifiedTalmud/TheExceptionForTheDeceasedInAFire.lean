import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 44a:1. The argument from 43b assumes a distraught relative facing fire. The feared consequence of refusal is extinguishing. The Boolean describes exposure to that concern, not a prediction of behavior. Yehuda ben Sheila reports through Rav Asi in Rabbi Yoḥanan’s name. The decision follows Rabbi Yehuda ben Lakish for a corpse. Encode only this exceptional route to atypical removal, leaving unrelated movement undecided. -/
namespace Talmud.TheExceptionForTheDeceasedInAFire
open Catalog

def words : List String := ["אי", "לא", "שרית", "ליה", "אתי", "לכבויי", "א\"ר", "יהודה", "בן", "שילא", "א\"ר", "אסי", "א\"ר", "יוחנן", "הלכה", "כר'", "יהודה", "בן", "לקיש", "במת:"]

abbrev rescue842 (fire bereaved exceptional : Bool) := fire && bereaved && exceptional

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-sheila» then decide ((words.drop 7).take 3 = ["יהודה", "בן", "שילא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 1 = ["יוחנן"]) else
  if p = «rebbi-jehudah-b-laqish» then decide ((words.drop 16).take 3 = ["יהודה", "בן", "לקיש"]) else
  false

theorem textualCase (fire bereaved : Bool) :
    (inPassage «rav-yehudah-b-sheila» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-jehudah-b-laqish» = true ∧
     (words.drop 0).take 6 = ["אי", "לא", "שרית", "ליה", "אתי", "לכבויי"]) ∧
    ((fire && bereaved && !rescue842 fire bereaved false) = true ↔ fire = true ∧ bereaved = true) := by
  refine ⟨by decide, ?_⟩
  cases fire <;> cases bereaved <;> decide

theorem consequence (bereaved : Bool) :
    (inPassage «rav-yehudah-b-sheila» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-jehudah-b-laqish» = true ∧
     (words.drop 14).take 6 = ["הלכה", "כר'", "יהודה", "בן", "לקיש", "במת:"]) ∧
    (rescue842 true true true = true ∧ rescue842 false bereaved true = false) := by
  refine ⟨by decide, ?_⟩
  cases bereaved <;> decide

end Talmud.TheExceptionForTheDeceasedInAFire

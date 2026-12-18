import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 24a:27. For the proposed substitute oath, model the parties after an agreement. Rabbi Meir allows withdrawal and the Sages bar it. With no other reason to invalidate the arrangement, absence of withdrawal is necessary and sufficient for both to retain it. -/
namespace Talmud.OathSubstituteRetraction
open Catalog

def words : List String := ["איתיביה", "רב", "אחא", "בר", "תחליפא", "לרבא", "היה", "חייב", "לחבירו", "שבועה", "ואמר", "לו", "דור", "לי", "בחיי", "ראשך", "רבי", "מאיר", "אומר", "יכול", "לחזור", "בו", "וחכמים", "אומרים", "אין", "יכול", "לחזור", "בו"]

def stands (meir retract : Bool) := !(meir && retract)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 5).take 1 = ["לרבא"]) else
  if p = «rabbi-meir» then decide ((words.drop 16).take 2 = ["רבי", "מאיר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-aha-b-tahlifa» then decide ((words.drop 1).take 4 = ["רב", "אחא", "בר", "תחליפא"]) else
  false

theorem textualCase (withdraw : Bool) :
    (participant «rav-aha-b-tahlifa» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 4 = ["דור", "לי", "בחיי", "ראשך"] ∧
     (words.drop 16).take 6 = ["רבי", "מאיר", "אומר", "יכול", "לחזור", "בו"]) ∧
    (stands true withdraw ≠ stands false withdraw ↔ withdraw = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases withdraw <;> decide

theorem consequence (w : Bool) :
    (participant «rav-aha-b-tahlifa» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 22).take 6 = ["וחכמים", "אומרים", "אין", "יכול", "לחזור", "בו"]) ∧
    ((stands true w = true ∧ stands false w = true) ↔ w = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.OathSubstituteRetraction

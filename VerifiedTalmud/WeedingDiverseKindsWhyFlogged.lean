import VerifiedTalmud.Catalog
/-! 2b:8–10. The flags mark Rabbah’s view that weeding is plowing and a basis in maintaining diverse kinds. On Rav Yosef’s view of sowing, the lashes follow at once. He grounds the lashes in maintaining diverse kinds, following Rabbi Akiva, so his view of plowing stands. -/
namespace Talmud.WeedingDiverseKindsWhyFlogged
open Catalog

def paragraph8 : List String := ["איתיביה", "רב", "יוסף", "לרבה", "המנכש", "והמחפה", "לכלאים", "לוקה", "רבי", "עקיבא", "אומר", "אף", "המקיים"]
def paragraph9 : List String := ["בשלמא", "לדידי", "דאמינא", "משום", "זורע", "היינו", "דאסירא", "זריעה", "בכלאים", "אלא", "לדידך", "דאמרת", "משום", "חורש", "חרישה", "בכלאים", "מי", "אסירא"]
def paragraph10 : List String := ["אמר", "ליה", "משום", "מקיים"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev flogged (plowingView maintainingBasis : Bool) := !plowingView || maintainingBasis

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["איתיביה", "רב", "יוסף"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 3).take 1 = ["לרבה"]) else
  if p = «rabbi-akiva» then decide ((words.drop 8).take 3 = ["רבי", "עקיבא", "אומר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 22).take 9 = ["אלא", "לדידך", "דאמרת", "משום", "חורש", "חרישה", "בכלאים", "מי", "אסירא"]) ∧
    (flogged false m = true ∧ flogged true false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 31).take 4 = ["אמר", "ליה", "משום", "מקיים"]) ∧
    (flogged true true = true ∧ (flogged true m = true ↔ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WeedingDiverseKindsWhyFlogged

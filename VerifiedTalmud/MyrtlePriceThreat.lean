import VerifiedTalmud.Catalog
/-! 34b:6–7. The flag records whether the myrtle sellers charge a fair price. Compare three cropped branches, which Rabbi Tarfon accepts, with the single uncropped branch needed on Rabbi Akiva’s view. The text says the first are common and the second is not. -/
namespace Talmud.MyrtlePriceThreat
open Catalog

def paragraph6 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "טרפון", "ואזדא", "שמואל", "לטעמיה", "דאמר", "להו", "שמואל", "להנהו", "דמזבני", "אסא", "אשוו", "וזבינו", "ואי", "לא", "דרישנא", "לכו", "כרבי", "טרפון"]
def paragraph7 : List String := ["מ\"ט", "אילימא", "משום", "דמיקל", "ולידרוש", "להו", "כרבי", "עקיבא", "דמיקל", "טפי", "תלתא", "קטומי", "שכיחי", "חד", "ולא", "קטום", "לא", "שכיח:"]

def words : List String := paragraph6 ++ paragraph7
abbrev lenientRuling (fairPrice : Bool) := !fairPrice

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 7).take 1 = ["טרפון"]) else
  if p = «rabbi-akiva» then decide ((words.drop 32).take 1 = ["עקיבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 17).take 8 = ["אשוו", "וזבינו", "ואי", "לא", "דרישנא", "לכו", "כרבי", "טרפון"]) ∧
    (lenientRuling f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (t a : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 35).take 8 = ["תלתא", "קטומי", "שכיחי", "חד", "ולא", "קטום", "לא", "שכיח:"]) ∧
    (t = 3 → a = 1 → a < t ∧ t - a = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MyrtlePriceThreat

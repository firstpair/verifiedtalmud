import VerifiedTalmud.Catalog
/-! 75b:5–6. “In its place” is read as “like its place”: the city will be raised by as many parasangs as its extent, and an elder told Rabba (left unnamed, as plain רבה here is not settled) that the old Jerusalem measured three parasangs. The returning exiles fly “as a cloud” to the raised city, so the cloud reaches at least the height of the raised city, three parasangs. -/
namespace Talmud.JerusalemRaisedThreeParasangs
open Catalog

def paragraph5 : List String := ["ואמר", "רבה", "א\"ר", "יוחנן", "עתיד", "הקב\"ה", "להגביה", "את", "ירושלים", "ג'", "פרסאות", "למעלה", "שנאמר", "(זכריה", "יד,", "י)", "וראמה", "וישבה", "תחתיה", "מאי", "תחתיה", "כתחתיה", "וממאי", "דהאי", "תחתיה", "תלתא", "פרסי", "הויא", "אמר", "רבה", "אמר", "לי", "ההוא", "סבא", "לדידי", "חזי", "לי", "ירושלים", "קמייתא", "ותלתא", "פרסי", "הויא"]
def paragraph6 : List String := ["ושמא", "תאמר", "יש", "צער", "לעלות", "תלמוד", "לומר", "(ישעיהו", "ס,", "ח)", "מי", "אלה", "כעב", "תעופינה", "וכיונים", "אל", "ארובותיהם", "אמר", "רב", "פפא", "ש\"מ", "האי", "עיבא", "תלתא", "פרסי", "מידלי"]

def words : List String := paragraph5 ++ paragraph6
abbrev jerusalemArea : Nat := 3
abbrev raisedBy (area : Nat) : Nat := area
abbrev cloudReaches (cloud city : Nat) : Prop := cloud ≥ city

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rav-pappa» then decide ((words.drop 59).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 4).take 8 = ["עתיד", "הקב\"ה", "להגביה", "את", "ירושלים", "ג'", "פרסאות", "למעלה"]) ∧
    (raisedBy jerusalemArea = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 59).take 9 = ["אמר", "רב", "פפא", "ש\"מ", "האי", "עיבא", "תלתא", "פרסי", "מידלי"]) ∧
    (cloudReaches c (raisedBy jerusalemArea) ↔ c ≥ 3) := by
  refine ⟨by decide, ?_⟩
  unfold cloudReaches raisedBy jerusalemArea
  omega

end Talmud.JerusalemRaisedThreeParasangs

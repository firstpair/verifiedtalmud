import VerifiedTalmud.Catalog
/-! 23a:11–12. The flags mark a bill signed for her and following Rabbi Meir, for whom the signing witnesses effect the divorce, so writing for her sake has no force. Reading 1 (Rabba bar bar Ḥana) assigns the mishna to the tanna abbreviated ר"א; reading 2 (Rabbi Zerika) to Rabbi Meir. They are amora’im disputing Rabbi Yoḥanan’s view. The abbreviation is not linked. -/
namespace Talmud.NotTorahMeansNoForceOfLishmah
open Catalog

def paragraph11 : List String := ["ורבי", "זריקא", "אמר", "רבי", "יוחנן", "אינה", "תורה", "מאי", "אינה", "תורה", "אמר", "רבי", "אבא", "כאן", "הודיעך", "שאין", "כח", "לשמה", "ור\"מ", "היא", "דאמר", "עדי", "חתימה", "כרתי"]
def paragraph12 : List String := ["והאמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "ר\"א", "היא", "אמוראי", "נינהו", "ואליבא", "דר'", "יוחנן:"]

def words : List String := paragraph11 ++ paragraph12
abbrev validWithoutLishmahWriting (signedForHer followsMeir : Bool) := signedForHer && followsMeir
abbrev readingOf (p : Person) : Nat := if p = «rabbah-bar-bar-chanah» then 1 else if p = «rabbi-zerika» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-zerika» then decide ((words.drop 0).take 3 = ["ורבי", "זריקא", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 3 = ["רבי", "יוחנן", "אינה"]) else
  if p = «rabbi-abba» then decide ((words.drop 10).take 4 = ["אמר", "רבי", "אבא", "כאן"]) else
  if p = «rabbi-meir» then decide ((words.drop 18).take 2 = ["ור\"מ", "היא"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 25).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (s m : Bool) :
    (inPassage «rabbi-zerika» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 13).take 7 = ["כאן", "הודיעך", "שאין", "כח", "לשמה", "ור\"מ", "היא"]) ∧
    (validWithoutLishmahWriting s m = true ↔ s = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-zerika» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 34).take 3 = ["אמוראי", "נינהו", "ואליבא"]) ∧
    (readingOf «rabbah-bar-bar-chanah» = 1 ∧ readingOf «rabbi-zerika» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotTorahMeansNoForceOfLishmah

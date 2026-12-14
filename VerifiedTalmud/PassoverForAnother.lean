import VerifiedTalmud.Catalog
/-! 36a:8–10. Rabbi Yirmeya transmits through Rabbi Abbahu Rabbi Yoḥanan’s rule that an offering once rejected stays rejected. Rabbi Zeira says “a lamb for a household” is not biblical law, so the inference fails. -/
namespace Talmud.PassoverForAnother
open Catalog

def paragraph8 : List String := ["ואי", "דאכלה", "כשהיא", "פקחת", "ונשתטית,", "הא", "אמר", "רבי", "ירמיה", "אמר", "רבי", "אבהו", "אמר", "רבי", "יוחנן", "אכל", "חלב", "והפריש", "קרבן", "ונשתטה", "וחזר", "ונשתפה", "פסול", "הואיל", "ונדחה", "ידחה"]
def paragraph9 : List String := ["אלא", "מעתה", "יביא", "אדם", "פסח", "על", "חבירו", "שכן", "אדם", "מביא", "על", "בניו", "ועל", "בנותיו", "הקטנים", "אלמה", "אמר", "רבי", "אלעזר", "הפריש", "פסח", "על", "חבירו", "לא", "עשה", "כלום"]
def paragraph10 : List String := ["אמר", "רבי", "זירא", "שה", "לבית", "אבות", "(שמות", "יב,", "ג)", "לאו", "דאורייתא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev fit (wasRejected : Bool) := !wasRejected
abbrev proves (householdBiblical : Bool) := householdBiblical

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 7).take 2 = ["רבי", "ירמיה"]) else
  if p = «rabbi-abahu» then decide ((words.drop 10).take 2 = ["רבי", "אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 2 = ["רבי", "יוחנן"]) else
  if p = «rav-zera» then decide ((words.drop 53).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 23).take 3 = ["הואיל", "ונדחה", "ידחה"]) ∧
    (fit r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 52).take 6 = ["אמר", "רבי", "זירא", "שה", "לבית", "אבות"]) ∧
    (proves false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PassoverForAnother

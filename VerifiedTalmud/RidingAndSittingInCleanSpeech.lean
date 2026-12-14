import VerifiedTalmud.Catalog
/-! 3a:12–14. The first flag marks the male zav, the second a woman on a camel. For a woman the Torah otherwise says “sitting”, the cleaner term (school of Rabbi Yishmael). Fear of camels made riding astride the normal way, so the euphemism does not apply; the Gemara then raises Moses setting his wife on the donkey. -/
namespace Talmud.RidingAndSittingInCleanSpeech
open Catalog

def paragraph12 : List String := ["תניא", "דבי", "רבי", "ישמעאל", "לעולם", "יספר", "אדם", "בלשון", "נקיה", "שהרי", "בזב", "קראו", "מרכב", "ובאשה", "קראו", "מושב", "ואומר", "(איוב", "טו,", "ה)", "ותבחר", "לשון", "ערומים", "ואומר", "(איוב", "לג,", "ג)", "ודעת", "שפתי", "ברור", "מללו"]
def paragraph13 : List String := ["מאי", "ואומר", "וכי", "תימא", "הני", "מילי", "בדאורייתא", "אבל", "בדרבנן", "לא", "תא", "שמע", "ואומר", "ותבחר", "לשון", "ערומים", "וכי", "תימא", "הני", "מילי", "בדרבנן", "אבל", "במילי", "דעלמא", "לא", "ואומר", "ודעת", "שפתי", "ברור", "מללו"]
def paragraph14 : List String := ["ובאשה", "לא", "כתיב", "בה", "מרכב", "והכתיב", "(בראשית", "כד,", "סא)", "ותקם", "רבקה", "ונערותיה", "ותרכבנה", "על", "הגמלים", "התם", "משום", "ביעתותא", "דגמלים", "אורחא", "היא", "והכתיב", "(שמות", "ד,", "כ)", "ויקח", "משה", "את", "אשתו", "ואת", "בניו", "וירכיבם", "על", "החמור", "התם"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev saysRiding (isZav onCamel : Bool) := isZav || onCamel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rebecca» then decide ((words.drop 71).take 1 = ["רבקה"]) else
  if p = «moses» then decide ((words.drop 87).take 1 = ["משה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rebecca» = true ∧
     inPassage «moses» = true ∧
     (words.drop 10).take 6 = ["בזב", "קראו", "מרכב", "ובאשה", "קראו", "מושב"]) ∧
    (saysRiding false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rebecca» = true ∧
     inPassage «moses» = true ∧
     (words.drop 76).take 4 = ["התם", "משום", "ביעתותא", "דגמלים"]) ∧
    (saysRiding false true = true ∧ saysRiding false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RidingAndSittingInCleanSpeech

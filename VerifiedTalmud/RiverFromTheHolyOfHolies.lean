import VerifiedTalmud.Catalog
/-! 100a:6. He cites Ezekiel’s verse, and the elder adds that Rabbi Yoḥanan said the same; the model needs both. The elder’s “well said” approves of the teaching as if his confirmation were needed; Rabbi Yirmeya asks whether that looks like contempt. -/
namespace Talmud.RiverFromTheHolyOfHolies
open Catalog

def words : List String := ["יתיב", "רבי", "ירמיה", "קמיה", "דרבי", "זירא", "ויתיב", "וקאמר", "עתיד", "הקב\"ה", "להוציא", "נחל", "מבית", "קדשי", "הקדשים", "ועליו", "כל", "מיני", "מגדים", "שנאמר", "(יחזקאל", "מז,", "יב)", "ועל", "הנחל", "יעלה", "על", "שפתו", "מזה", "ומזה", "כל", "עץ", "מאכל", "לא", "יבול", "עלהו", "ולא", "יתם", "פריו", "לחדשיו", "יבכר", "כי", "מימיו", "מן", "המקדש", "[המה]", "יוצאים", "והיה", "פריו", "למאכל", "ועלהו", "לתרופה", "א\"ל", "ההוא", "סבא", "יישר", "וכן", "אמר", "ר'", "יוחנן", "(יישר)", "אמר", "ליה", "ר'", "ירמיה", "לרבי", "זירא", "כי", "האי", "גונא", "מיחזי", "אפקרותא"]

abbrev supported (verseCited sageAgrees : Bool) := verseCited && sageAgrees
abbrev appearsDisrespectful (approvesSage asIfConfirming : Bool) := approvesSage && asIfConfirming

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["רבי", "ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 4).take 2 = ["דרבי", "זירא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 59).take 1 = ["יוחנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 5 = ["להוציא", "נחל", "מבית", "קדשי", "הקדשים"]) ∧
    (supported true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 67).take 5 = ["כי", "האי", "גונא", "מיחזי", "אפקרותא"]) ∧
    (appearsDisrespectful true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RiverFromTheHolyOfHolies

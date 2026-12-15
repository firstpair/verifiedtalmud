import VerifiedTalmud.Catalog
/-! 44a:7. View 0 and view 1 are the anonymous readings, view 2 that of Rabbi Eliezer son of Rabbi Yose HaGelili; the clause numbers follow the verse. The first reading has Bible, Mishna and Gemara; the second Bible with Mishna, Gemara and good deeds. He puts Bible, Mishna and Gemara in the first clause and good deeds in the second. -/
namespace Talmud.PrepareYourWorkOutside
open Catalog

def words : List String := ["ד\"א", "הכן", "בחוץ", "מלאכתך", "זה", "מקרא", "ועתדה", "בשדה", "לך", "זה", "משנה", "אחר", "ובנית", "ביתך", "זה", "גמ'", "ד\"א", "הכן", "בחוץ", "מלאכתך", "זה", "מקרא", "ומשנה", "ועתדה", "בשדה", "לך", "זה", "גמרא", "אחר", "ובנית", "ביתך", "אלו", "מעשים", "טובים", "ר'", "אליעזר", "בנו", "של", "ר\"י", "הגלילי", "אומר", "הכן", "בחוץ", "מלאכתך", "זה", "מקרא", "ומשנה", "וגמרא", "ועתדה", "בשדה", "לך", "אלו", "מעשים", "טובים", "אחר", "ובנית", "ביתך", "דרוש", "וקבל", "שכר"]

abbrev topicOf (view clause : Nat) : String := match view, clause with
  | 0, 0 => "Bible" | 0, 1 => "Mishna" | 0, 2 => "Gemara"
  | 1, 0 => "Bible and Mishna" | 1, 1 => "Gemara" | 1, 2 => "good deeds"
  | 2, 0 => "Bible, Mishna and Gemara" | 2, 1 => "good deeds" | _, _ => "study and reward"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-r-yose-hagelili» then decide ((words.drop 35).take 3 = ["אליעזר", "בנו", "של"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-r-yose-hagelili» = true ∧
     (words.drop 4).take 7 = ["זה", "מקרא", "ועתדה", "בשדה", "לך", "זה", "משנה"]) ∧
    (topicOf 0 1 = "Mishna" ∧ topicOf 1 2 = "good deeds") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-r-yose-hagelili» = true ∧
     (words.drop 44).take 4 = ["זה", "מקרא", "ומשנה", "וגמרא"]) ∧
    (topicOf 2 0 = "Bible, Mishna and Gemara" ∧ topicOf 2 1 = "good deeds") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrepareYourWorkOutside

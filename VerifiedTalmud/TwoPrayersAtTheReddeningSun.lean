import VerifiedTalmud.Catalog
/-! 118b:6. Rabbi Yosei expresses a wish. Rabbi Ḥiyya bar Abba reports Rabbi Yoḥanan’s commendation. Model the preferred occasions as sunrise and a moment near nightfall, without excluding the validity of prayer otherwise. Read with the sun and before the moon as the two occasions supplied by the aligned interpretation. Any increasing pair chosen from them must be the morning and then the afternoon. -/
namespace Talmud.TwoPrayersAtTheReddeningSun
open Catalog

def words : List String := ["א\"ר", "יוסי", "יהא", "חלקי", "ממתפללים", "עם", "דמדומי", "חמה", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "מצוה", "להתפלל", "עם", "דמדומי", "חמה", "א\"ר", "זירא", "מאי", "קרא", "(תהלים", "עב,", "ה)", "ייראוך", "עם", "שמש", "ולפני", "ירח", "דור", "דורים"]

abbrev prayer873 (rise dusk t : Nat) := t = rise ∨ t = dusk

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 1 = ["יוסי"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 9).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 1 = ["יוחנן"]) else
  if p = «rav-zera» then decide ((words.drop 20).take 1 = ["זירא"]) else
  false

theorem textualCase (rise t dusk : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 2).take 6 = ["יהא", "חלקי", "ממתפללים", "עם", "דמדומי", "חמה"] ∧
     (words.drop 14).take 5 = ["מצוה", "להתפלל", "עם", "דמדומי", "חמה"]) ∧
    (rise < t → t < dusk → ¬ prayer873 rise dusk t) := by
  refine ⟨by decide, ?_⟩
  unfold prayer873
  omega

theorem consequence (rise dusk x y : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 26).take 7 = ["ייראוך", "עם", "שמש", "ולפני", "ירח", "דור", "דורים"]) ∧
    (rise < dusk → prayer873 rise dusk x → prayer873 rise dusk y → x < y → x = rise ∧ y = dusk) := by
  refine ⟨by decide, ?_⟩
  unfold prayer873
  omega

end Talmud.TwoPrayersAtTheReddeningSun

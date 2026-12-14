import VerifiedTalmud.Catalog
/-! 119a:3–4. Thirteen coins, one at each of thirteen butchers. Rabbi Abbahu, Rav Anan and the school of Rabbi Yishmael follow in the same paragraph. The numbers give the order: roasting a head, salting a fish, kindling lamps, twisting wicks and cutting beets. Rabba is taken as Rabba bar Naḥmani, the colleague of Rav Yosef. -/
namespace Talmud.SagesPrepareForShabbat
open Catalog

def paragraph3 : List String := ["רבי", "אבא", "זבן", "בתליסר", "אסתירי", "פשיטי", "בישרא", "מתליסר", "טבחי", "ומשלים", "להו", "אצינורא", "דדשא", "ואמר", "להו", "אשור", "הייא", "אשור", "הייא", "ר'", "אבהו", "הוה", "יתיב", "אתכתקא", "דשינא", "ומושיף", "נורא", "רב", "ענן", "לביש", "גונדא", "דתנא", "דבי", "רבי", "ישמעאל", "בגדים", "שבישל", "בהן", "קדירה", "לרבו", "אל", "ימזוג", "בהן", "כוס", "לרבו"]
def paragraph4 : List String := ["רב", "ספרא", "מחריך", "רישא", "רבא", "מלח", "שיבוטא", "רב", "הונא", "מדליק", "שרגי", "רב", "פפא", "גדיל", "פתילתא", "רב", "חסדא", "פרים", "סילקא", "רבה", "ורב", "יוסף", "מצלחי", "ציבי", "ר'", "זירא", "מצתת", "צתותי", "רב", "נחמן", "בר", "יצחק", "מכתף", "ועייל", "מכתף", "ונפיק", "אמר", "אילו", "מקלעין", "לי", "ר'", "אמי", "ור'", "אסי", "מי", "לא", "מכתיפנא", "קמייהו", "ואיכא", "דאמרי", "ר'", "אמי", "ורבי", "אסי", "מכתפי", "ועיילי", "מכתפי", "ונפקי", "אמרי", "אילו", "איקלע", "לן", "רבי", "יוחנן", "מי", "לא", "מכתפינן", "קמיה"]

def words : List String := paragraph3 ++ paragraph4
abbrev total (butchers perButcher : Nat) : Nat := butchers * perButcher
def task (p : Person) : Nat := if p = «rav-safra» then 1 else if p = «rava» then 2 else if p = «rav-huna» then 3 else if p = «rav-pappa» then 4 else if p = «rav-chisda» then 5 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 0).take 3 = ["רבי", "אבא", "זבן"]) else
  if p = «rabbi-abahu» then decide ((words.drop 19).take 4 = ["ר'", "אבהו", "הוה", "יתיב"]) else
  if p = «rav-anan» then decide ((words.drop 27).take 3 = ["רב", "ענן", "לביש"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 32).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  if p = «rav-safra» then decide ((words.drop 45).take 3 = ["רב", "ספרא", "מחריך"]) else
  if p = «rava» then decide ((words.drop 49).take 3 = ["רבא", "מלח", "שיבוטא"]) else
  if p = «rav-huna» then decide ((words.drop 52).take 3 = ["רב", "הונא", "מדליק"]) else
  if p = «rav-pappa» then decide ((words.drop 56).take 3 = ["רב", "פפא", "גדיל"]) else
  if p = «rav-chisda» then decide ((words.drop 60).take 3 = ["רב", "חסדא", "פרים"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 64).take 3 = ["רבה", "ורב", "יוסף"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 65).take 3 = ["ורב", "יוסף", "מצלחי"]) else
  if p = «rav-zera» then decide ((words.drop 69).take 3 = ["ר'", "זירא", "מצתת"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 73).take 5 = ["רב", "נחמן", "בר", "יצחק", "מכתף"]) else
  if p = «rabbi-ammi» then decide ((words.drop 85).take 4 = ["ר'", "אמי", "ור'", "אסי"]) else
  if p = «rabbi-assi» then decide ((words.drop 87).take 3 = ["ור'", "אסי", "מי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 107).take 4 = ["רבי", "יוחנן", "מי", "לא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rav-anan» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 7 = ["זבן", "בתליסר", "אסתירי", "פשיטי", "בישרא", "מתליסר", "טבחי"]) ∧
    (total 13 1 = 13) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rav-anan» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 45).take 19 = ["רב", "ספרא", "מחריך", "רישא", "רבא", "מלח", "שיבוטא", "רב", "הונא", "מדליק", "שרגי", "רב", "פפא", "גדיל", "פתילתא", "רב", "חסדא", "פרים", "סילקא"]) ∧
    (task «rav-safra» = 1 ∧ task «rava» = 2 ∧ task «rav-huna» = 3 ∧ task «rav-pappa» = 4 ∧ task «rav-chisda» = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SagesPrepareForShabbat

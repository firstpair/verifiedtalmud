import VerifiedTalmud.Catalog
/-! 86a:2–3. Rabbi Ḥiyya bar Abba reports in Rabbi Yoḥanan’s name that Rabbi taught Rabbi Shimon’s view as that of the Sages. Rabbi Shimon is taken as bar Yoḥai. This is the possibility the Gemara raises and then excludes. -/
namespace Talmud.UnfitSlaughterAndCovering
open Catalog

def paragraph2 : List String := ["ולמ\"ד", "צא", "נחור", "מ\"ט", "לא", "אמר", "צא", "טרוף", "וכי", "תימא", "קסבר", "שחיטה", "שאינה", "ראויה", "שמה", "שחיטה", "והא", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "ראה", "רבי", "דבריו", "של", "רבי", "שמעון", "בכסוי", "הדם", "ושנאו", "בלשון", "חכמים"]
def paragraph3 : List String := ["לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "צא", "טרוף", "דשחיטה", "שאינה", "ראויה", "לא", "שמה", "שחיטה", "אבל", "צא", "נחור", "אימא", "אין", "שחיטה", "לעוף", "מן", "התורה", "ונחירתו", "זו", "היא", "שחיטתו", "וליבעי", "כסוי", "קמ\"ל", "כאשר", "צויתיך"]

def words : List String := paragraph2 ++ paragraph3
abbrev needsCovering (slaughtered fitToEat shimonView : Bool) := slaughtered && (fitToEat || !shimonView)
abbrev stabbingCounts (stabbed torahRequiresSlaughter : Bool) := stabbed && !torahRequiresSlaughter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 18).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 22).take 1 = ["יוחנן"]) else
  if p = «rabi» then decide ((words.drop 24).take 2 = ["רבי", "דבריו"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 27).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 5 = ["שחיטה", "שאינה", "ראויה", "שמה", "שחיטה"]) ∧
    (needsCovering true f true = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 51).take 9 = ["אין", "שחיטה", "לעוף", "מן", "התורה", "ונחירתו", "זו", "היא", "שחיטתו"]) ∧
    (stabbingCounts true t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.UnfitSlaughterAndCovering

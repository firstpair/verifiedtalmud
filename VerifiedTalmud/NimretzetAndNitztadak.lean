import VerifiedTalmud.Catalog
/-! 105a:4–5. One word for each of its five letters, none skipped: adulterer, Moabite, murderer, oppressor, abomination. Five letters, none skipped, five words: honest, righteous, pure, innocent, holy. His name is abbreviated in the Hebrew; the link rests on “bar Yitzḥak.” -/
namespace Talmud.NimretzetAndNitztadak
open Catalog

def paragraph4 : List String := ["דבי", "רבי", "נתן", "אמרי", "(במדבר", "כב,", "לב)", "כי", "יר\"ט", "הדרך", "לנגדי", "יראה", "ראתה", "נטתה", "דבי", "רבי", "ישמעאל", "תנא", "(ויקרא", "כג,", "יד)", "כרמ\"ל", "כר", "מלא", "רב", "אחא", "בר", "יעקב", "אמר", "(מלכים", "א", "ב,", "ח)", "והוא", "קללני", "קללה", "נמרצ\"ת", "נוטריקון", "נואף", "הוא", "מואבי", "הוא", "רוצח", "הוא", "צורר", "הוא", "תועבה", "הוא"]
def paragraph5 : List String := ["ר\"נ", "בר", "יצחק", "אמר", "(בראשית", "מד,", "טז)", "מה", "נדבר", "ומה", "נצטד\"ק", "נכונים", "אנחנו", "צדיקים", "אנחנו", "טהורים", "אנחנו", "דכים", "אנחנו", "קדושים", "אנחנו:"]

def words : List String := paragraph4 ++ paragraph5
abbrev expansion (letters skipped : Nat) : Nat := letters - skipped

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 0).take 4 = ["דבי", "רבי", "נתן", "אמרי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 14).take 4 = ["דבי", "רבי", "ישמעאל", "תנא"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 24).take 5 = ["רב", "אחא", "בר", "יעקב", "אמר"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 49).take 3 = ["בר", "יצחק", "אמר"]) else
  false

theorem textualCase (l k : Nat) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 38).take 10 = ["נואף", "הוא", "מואבי", "הוא", "רוצח", "הוא", "צורר", "הוא", "תועבה", "הוא"]) ∧
    (l = 5 → k = 0 → expansion l k = 5) := by
  refine ⟨by decide, ?_⟩
  unfold expansion
  omega

theorem consequence (l k : Nat) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 59).take 10 = ["נכונים", "אנחנו", "צדיקים", "אנחנו", "טהורים", "אנחנו", "דכים", "אנחנו", "קדושים", "אנחנו:"]) ∧
    (l = 5 → k = 0 → expansion l k = 5) := by
  refine ⟨by decide, ?_⟩
  unfold expansion
  omega

end Talmud.NimretzetAndNitztadak

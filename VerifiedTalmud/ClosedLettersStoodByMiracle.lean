import VerifiedTalmud.Catalog
/-! 104a:1–2. The flags mark a closed letter and that the writing was cut through the tablets. Rav Ḥisda: the centres of the closed mem and samekh stood only by miracle. The final forms are attributed to the Seers by Rabbi Yirmeya, or some say Rabbi Ḥiyya bar Abba; both are named as alternative attributions. The flags mark a prophet and a new element of Torah. A prophet may not introduce anything new; the forms existed, were forgotten, and the Seers re-established them, which is not new. -/
namespace Talmud.ClosedLettersStoodByMiracle
open Catalog

def paragraph1 : List String := ["עלויי", "קא", "מעלי", "ליה", "דאמר", "רב", "חסדא", "מ\"ם", "וסמ\"ך", "שבלוחות", "בנס", "היו", "עומדין", "אלא", "סתום", "ועשאו", "פתוח", "גרועי", "קא", "מגרע", "ליה", "דאמר", "ר'", "ירמיה", "ואיתימא", "ר'", "חייא", "בר", "אבא", "מנצפך", "צופים", "אמרום"]
def paragraph2 : List String := ["ותיסברא", "והכתיב", "(ויקרא", "כז,", "לד)", "אלה", "המצות", "שאין", "הנביא", "רשאי", "לחדש", "דבר", "מעתה", "אלא", "מיהוה", "הואי", "מידע", "לא", "הוה", "ידעין", "הי", "באמצע", "תיבה", "הי", "בסוף", "תיבה", "ואתו", "צופים", "תקנינהו", "ואכתי", "אלה", "המצות", "שאין", "הנביא", "רשאי", "לחדש", "דבר", "מעתה", "אלא", "שכחום", "וחזרו", "ויסדום"]

def words : List String := paragraph1 ++ paragraph2
abbrev needsMiracle (closedLetter cutThrough : Bool) : Bool := closedLetter && cutThrough
abbrev mayIntroduce (prophet novel : Bool) : Bool := !(prophet && novel)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 5).take 2 = ["רב", "חסדא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 22).take 2 = ["ר'", "ירמיה"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 25).take 4 = ["ר'", "חייא", "בר", "אבא"]) else
  false

theorem textualCase (c l : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 9).take 4 = ["שבלוחות", "בנס", "היו", "עומדין"]) ∧
    (needsMiracle true true = true ∧ needsMiracle false c = false ∧ needsMiracle l false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases l <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 39).take 6 = ["שאין", "הנביא", "רשאי", "לחדש", "דבר", "מעתה"]) ∧
    (mayIntroduce true false = true ∧ mayIntroduce true true = false ∧ mayIntroduce false n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ClosedLettersStoodByMiracle

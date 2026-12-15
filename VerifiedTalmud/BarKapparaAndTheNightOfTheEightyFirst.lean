import VerifiedTalmud.Catalog
/-! 8a:2–4. The flags mark a woman after childbirth (rather than a zav) and that Beit Hillel’s reason is the extra verse “for a daughter”. If the verse is the reason, only the woman brings another offering; if there is no difference, the zav does too. The number is the day of the woman’s count on which she miscarries. The verse includes the night of the eighty-first: from then on the miscarriage brings another offering; within the eighty days it does not. Rabbi Ḥiyya, whom bar Kappara calls “the Babylonian” and “Iyya”, is named in the span. -/
namespace Talmud.BarKapparaAndTheNightOfTheEightyFirst
open Catalog

def paragraph2 : List String := ["ר'", "הושעיא", "הוה", "שכיח", "קמיה", "דבר", "קפרא", "שבקיה", "ואתא", "קמיה", "דרבי", "חייא", "יומא", "חד", "פגע", "ביה", "בעא", "מיניה", "זב", "שראה", "ג'", "ראיות", "בליל", "ח'", "מה", "ב\"ה", "אומרים", "בדבר", "זה"]
def paragraph3 : List String := ["טעמייהו", "דב\"ה", "במפלת", "בלילה", "משום", "דכתיב", "לבת", "אבל", "זב", "שראה", "ג'", "ראיות", "בליל", "ח'", "פטרי", "דלא", "מייתרי", "קראי", "או", "דלמא", "לא", "שנא"]
def paragraph4 : List String := ["א\"ל", "בר", "קפרא", "מה", "בבלי", "אומר", "בדבר", "זה", "אישתיק", "רבי", "הושעיא", "לא", "אמר", "כלום", "א\"ל", "בר", "קפרא", "צריכין", "לדברי", "עייא", "נחזור", "על", "הראשונות", "הרי", "הוא", "אומר", "לבת", "לרבות", "אור", "שמונים", "ואחד"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev bringsAgain (childbirth reasonIsVerse : Bool) := childbirth || !reasonIsVerse
abbrev extraOffering (day : Nat) : Nat := if 81 ≤ day then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 60).take 2 = ["רבי", "הושעיא"]) else
  if p = «bar-kappara» then decide ((words.drop 52).take 2 = ["בר", "קפרא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 10).take 2 = ["דרבי", "חייא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 33).take 3 = ["משום", "דכתיב", "לבת"]) ∧
    (bringsAgain true v = true ∧ bringsAgain false true = false ∧ bringsAgain false false = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (d : Nat) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 78).take 4 = ["לרבות", "אור", "שמונים", "ואחד"]) ∧
    (extraOffering 81 = 1 ∧ (d ≤ 80 → extraOffering d = 0)) := by
  refine ⟨by decide, ?_⟩
  simp [extraOffering] <;> omega

end Talmud.BarKapparaAndTheNightOfTheEightyFirst

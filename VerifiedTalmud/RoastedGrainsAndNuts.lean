import VerifiedTalmud.Catalog
/-! 109a:1–2. The flags record Rabbi Akiva’s roasted grains and nuts and Rabbi Eliezer’s snatching of the matzot. Count the eve of Passover and the eve of Yom Kippur once each. -/
namespace Talmud.RoastedGrainsAndNuts
open Catalog

def paragraph1 : List String := ["קליות", "ואגוזין", "בערב", "פסח", "כדי", "שלא", "ישנו", "וישאלו", "אמרו", "עליו", "על", "רבי", "עקיבא", "שהיה", "מחלק", "קליות", "ואגוזין", "לתינוקות", "בערב", "פסח", "כדי", "שלא", "ישנו", "וישאלו", "תניא", "רבי", "אליעזר", "אומר", "חוטפין", "מצות", "בלילי", "פסחים", "בשביל", "תינוקות", "שלא", "ישנו"]
def paragraph2 : List String := ["תניא", "אמרו", "עליו", "על", "ר'", "עקיבא", "מימיו", "לא", "אמר", "הגיע", "עת", "לעמוד", "בבהמ\"ד", "חוץ", "מערבי", "פסחים", "וערב", "יום", "הכפורים", "בע\"פ", "בשביל", "תינוקות", "כדי", "שלא", "ישנו", "וערב", "יוה\"כ", "כדי", "שיאכילו", "את", "בניהם"]

def words : List String := paragraph1 ++ paragraph2
abbrev staysAwake (givenTreats matzaSnatched : Bool) := givenTreats || matzaSnatched

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 10).take 3 = ["על", "רבי", "עקיבא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 25).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem textualCase (g m : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 28).take 8 = ["חוטפין", "מצות", "בלילי", "פסחים", "בשביל", "תינוקות", "שלא", "ישנו"]) ∧
    (staysAwake g m = false ↔ g = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases m <;> decide

theorem consequence (passoverEve atonementEve : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 49).take 6 = ["חוץ", "מערבי", "פסחים", "וערב", "יום", "הכפורים"]) ∧
    (passoverEve = 1 → atonementEve = 1 → passoverEve + atonementEve = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RoastedGrainsAndNuts

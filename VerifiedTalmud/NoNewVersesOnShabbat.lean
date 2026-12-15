import VerifiedTalmud.Catalog
/-! 37b:2–3. The first flag marks Shabbat, the second a passage read for the first time. So that the fathers are free for the delight of Shabbat; or because the children eat and drink and study is hard for them. The flags are as above. Shmuel said a change in routine is the start of intestinal illness; on a weekday a new passage is allowed. -/
namespace Talmud.NoNewVersesOnShabbat
open Catalog

def paragraph2 : List String := ["אלא", "גבי", "שבת", "היינו", "טעמא", "דאין", "קוראין", "בתחילה", "משום", "דיפנו", "אבהתהון", "דינוקי", "למצותא", "דשבתא", "ואיבעית", "אימא", "משום", "דבשבתא", "אכלין", "ושתין", "ויקיר", "עליהון", "עלמא", "כדאמר", "שמואל", "שינוי", "וסת", "תחילת", "חולי", "מעיים"]
def paragraph3 : List String := ["ולמאן", "דאמר", "שכר", "פיסוק", "טעמים", "מאי", "טעמא", "לא", "אמר", "שכר", "שימור", "קסבר", "בנות", "מי", "קא", "בעיין", "שימור"]

def words : List String := paragraph2 ++ paragraph3
abbrev beginNewPassage (onShabbat newMaterial : Bool) : Bool := !(onShabbat && newMaterial)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 23).take 2 = ["כדאמר", "שמואל"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 6 = ["משום", "דיפנו", "אבהתהון", "דינוקי", "למצותא", "דשבתא"]) ∧
    (beginNewPassage true n = !n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 23).take 7 = ["כדאמר", "שמואל", "שינוי", "וסת", "תחילת", "חולי", "מעיים"]) ∧
    (beginNewPassage false n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.NoNewVersesOnShabbat

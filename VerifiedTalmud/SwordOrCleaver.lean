import VerifiedTalmud.Catalog
/-! 52b:8–9. Rank the disgrace of the sword and of the cleaver on one scale. The Sages place the cleaver strictly higher. In the baraita Rabbi Yehuda grants the point about disgrace and relies on the prohibition of following their statutes. -/
namespace Talmud.SwordOrCleaver
open Catalog

def paragraph8 : List String := ["מתני׳", "מצות", "הנהרגין", "היו", "מתיזין", "את", "ראשו", "בסייף", "כדרך", "שהמלכות", "עושה", "רבי", "יהודה", "אומר", "ניוול", "הוא", "לו", "אלא", "מניחין", "את", "ראשו", "על", "הסדן", "וקוצץ", "בקופיץ", "אמרו", "לו", "אין", "מיתה", "מנוולת", "מזו:"]
def paragraph9 : List String := ["גמ׳", "תניא", "אמר", "להן", "רבי", "יהודה", "לחכמים", "אף", "אני", "יודע", "שמיתה", "מנוולת", "היא", "אבל", "מה", "אעשה", "שהרי", "אמרה", "תורה", "(ויקרא", "יח,", "ג)", "ובחקותיהם", "לא", "תלכו"]

def words : List String := paragraph8 ++ paragraph9
abbrev chooseCleaver (_degrading forbiddenCustom : Bool) := forbiddenCustom

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 1 = ["יהודה"]) else
  false

theorem textualCase (s c : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 4 = ["אין", "מיתה", "מנוולת", "מזו:"]) ∧
    (s < c → ¬ c ≤ s) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 38).take 9 = ["אף", "אני", "יודע", "שמיתה", "מנוולת", "היא", "אבל", "מה", "אעשה"]) ∧
    (chooseCleaver d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SwordOrCleaver

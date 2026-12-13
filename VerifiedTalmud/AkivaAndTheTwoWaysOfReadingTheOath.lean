import VerifiedTalmud.Catalog
/-! 21b:2–3. Compare extending the offering to past statements with limiting it to future conduct. Holding the other conditions fixed, only the former type distinguishes the scope. Model a future failure to eat as an omission. If lashes require an act, changing only that requirement can change the lashes decision without altering the offering for inadvertence. These are separate liability tests. -/
namespace Talmud.AkivaAndTheTwoWaysOfReadingTheOath
open Catalog

def paragraph2 : List String := ["לא", "זו", "היא", "דעל", "שגגתה", "פטור", "מקרבן", "אבל", "אכלתי", "ולא", "אכלתי", "על", "שגגתה", "חייב", "קרבן", "ור\"ע", "היא", "דמחייב", "לשעבר", "כלהבא"]
def paragraph3 : List String := ["הא", "אמרת", "רישא", "ר'", "ישמעאל", "היא", "רישא", "רבי", "ישמעאל", "וסיפא", "רבי", "עקיבא", "כולה", "ר\"ע", "ורישא", "לאו", "למעוטי", "אכלתי", "ולא", "אכלתי", "מקרבן", "אלא", "למעוטי", "אוכל", "ולא", "אכל", "ממלקות", "אבל", "קרבן", "מיחייב"]

def words : List String := paragraph2 ++ paragraph3
def cost (past inclusive : Bool) := !past || inclusive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 30).take 2 = ["רבי", "עקיבא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 27).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 15).take 5 = ["ור\"ע", "היא", "דמחייב", "לשעבר", "כלהבא"] ∧
     (words.drop 26).take 6 = ["רישא", "רבי", "ישמעאל", "וסיפא", "רבי", "עקיבא"]) ∧
    (cost p true ≠ cost p false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (i requires act : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 43).take 4 = ["אוכל", "ולא", "אכל", "ממלקות"] ∧
     (words.drop 47).take 3 = ["אבל", "קרבן", "מיחייב"]) ∧
    ((cost false i = true ∧ (!requires || act) = false) ↔ requires = true ∧ act = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases requires <;> cases act <;> decide

end Talmud.AkivaAndTheTwoWaysOfReadingTheOath

import VerifiedTalmud.Catalog
/-! 34b:1–2. The flag marks one who had broken her hymen with her finger, as Tamar had, so she could conceive the first time. Rabbi Yitzḥak adds that such women in Rabbi’s house were called Tamar. The flag marks Rabbi Eliezer, who permits it; the Sages call it the deed of Er and Onan and forbid it. -/
namespace Talmud.TamarAndTheHouseOfRabbi
open Catalog

def paragraph1 : List String := ["והא", "תמר", "בביאה", "ראשונה", "איעברא", "א\"ל", "תמר", "באצבע", "מעכה", "דאמר", "רבי", "יצחק", "כל", "מועכות", "של", "בית", "רבי", "תמר", "שמן", "ולמה", "נקרא", "שמן", "תמר", "ע\"ש", "תמר", "שמעכה", "באצבעה", "והא", "הוו", "ער", "ואונן", "ער", "ואונן", "שמשו", "שלא", "כדרכן"]
def paragraph2 : List String := ["מיתיבי", "כל", "עשרים", "וארבעה", "חדש", "דש", "מבפנים", "וזורה", "מבחוץ", "דברי", "ר'", "אליעזר", "א\"ל", "הללו", "אינו", "אלא", "כמעשה", "ער", "ואונן"]

def words : List String := paragraph1 ++ paragraph2
abbrev permittedWhileNursing (eliezer : Bool) : Bool := eliezer
abbrev conceivedFirstTime (brokeWithFinger : Bool) : Bool := brokeWithFinger

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 10).take 2 = ["רבי", "יצחק"]) else
  if p = «tamar» then decide ((words.drop 0).take 2 = ["והא", "תמר"]) else
  if p = «er-(firstborn-son-of-judah)» then decide ((words.drop 29).take 1 = ["ער"]) else
  if p = «onan» then decide ((words.drop 30).take 1 = ["ואונן"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 46).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «tamar» = true ∧
     inPassage «er-(firstborn-son-of-judah)» = true ∧
     inPassage «onan» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 3 = ["תמר", "באצבע", "מעכה"]) ∧
    (conceivedFirstTime true = true ∧ conceivedFirstTime false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «tamar» = true ∧
     inPassage «er-(firstborn-son-of-judah)» = true ∧
     inPassage «onan» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 41).take 4 = ["דש", "מבפנים", "וזורה", "מבחוץ"]) ∧
    (permittedWhileNursing true = true ∧ permittedWhileNursing false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TamarAndTheHouseOfRabbi

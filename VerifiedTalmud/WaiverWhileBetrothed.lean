import VerifiedTalmud.Catalog
/-! 49a:7–8. The baraita denies effect to the formula once the right is already held. The school of Rabbi Yannai limits the Mishna to a waiver written while she is still betrothed. Rav Kahana, cited in support, is not named because several sages bear the name. -/
namespace Talmud.WaiverWhileBetrothed
open Catalog

def paragraph7 : List String := ["וכי", "כתב", "לה", "מאי", "הוי", "והתניא", "האומר", "לחבירו", "דין", "ודברים", "אין", "לי", "על", "שדה", "זו", "ואין", "לי", "עסק", "בה", "וידי", "מסולקות", "ממנה", "לא", "אמר", "כלום"]
def paragraph8 : List String := ["אמרי", "לה", "דבי", "רבי", "ינאי", "מתניתין", "בכותב", "לה", "ועודה", "ארוסה", "וכדרב", "כהנא", "דאמר", "רב", "כהנא"]

def words : List String := paragraph7 ++ paragraph8
abbrev waiverWorks (betrothed : Bool) := betrothed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 27).take 3 = ["דבי", "רבי", "ינאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 8).take 7 = ["דין", "ודברים", "אין", "לי", "על", "שדה", "זו"] ∧
     (words.drop 22).take 3 = ["לא", "אמר", "כלום"]) ∧
    (waiverWorks false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 30).take 5 = ["מתניתין", "בכותב", "לה", "ועודה", "ארוסה"]) ∧
    (waiverWorks b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WaiverWhileBetrothed
